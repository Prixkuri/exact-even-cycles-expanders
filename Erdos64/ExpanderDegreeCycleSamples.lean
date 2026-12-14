import Erdos64.ExpanderDegreeShoreArc

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph MeasureTheory ExpanderExactCycles Finset Filter
open scoped Classical ENNReal
open private finite_rootedBall from Erdos64.ExpanderEscapeArcs
open private trace_distance from Erdos64.ExpanderDegreeShoreLaw

variable {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]

/-- A cut of size at most b that hits all b+1 samples hits two at a common
vertex. The common vertex belongs to a fixed finite ball and lies outside S. -/
theorem halfFamily_localizes_cut [DecidableEq V] (K S : Finset V) (r : V) (hr : r ∉ S)
    (b : ℕ) (avoid : 0 < halfPathMeasure G r {z | ∀ t, z (t+1) ∉ K ∪ S})
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2) :
    ∃ W : Finset V, 0 < halfFamilyMeasure G (fun _ : Fin (b+1) ↦ r)
      {z | (∀ i t, z i (t+1) ∉ K) ∧ ∀ T : Finset V, T.card ≤ b →
        (∃ i, ∀ t, z i t ∉ S ∪ T) ∨ ∃ a ∈ W, a ∈ T ∧ a ∉ S} := by
  let root : Fin (b+1) → V := fun _ ↦ r
  let E := Set.pi (Set.univ : Set (Fin (b+1))) (fun _ ↦ {z : ℕ → V | ∀ t, z (t+1) ∉ K ∪ S})
  have initial := halfFamily_rectangle_positive G root _ (fun _ ↦ avoid)
  obtain ⟨k,hk⟩ := halfFamily_cutoff G root E initial meeting
  refine ⟨(finite_rootedBall G r k).toFinset,hk.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [halfFamily_ae_legal G root transient meeting] with z hz good
  have safe (i : Fin (b+1)) (t : ℕ) := good.1 i (Set.mem_univ i) t
  have off (i : Fin (b+1)) (t : ℕ) : z i t ∉ S := by
    cases t with
    | zero => simpa [(hz.1 i).1,root] using hr
    | succ t => exact fun bad ↦ safe i t (mem_union_right _ bad)
  refine ⟨fun i t bad ↦ safe i t (mem_union_left _ bad),fun T small ↦ ?_⟩
  by_cases miss : ∃ i, ∀ t, z i t ∉ S ∪ T
  · exact Or.inl miss
  apply Or.inr
  have hit (i : Fin (b+1)) : ∃ a : T, ∃ t, z i t = a.val := by
    by_contra! none
    apply miss ⟨i,fun t h ↦ ?_⟩
    rcases mem_union.mp h with old | cut
    · exact off i t old
    · exact none ⟨z i t,cut⟩ t rfl
  choose a t ha using hit
  have notInj : ¬ Function.Injective a := by
    intro inj
    have count := Fintype.card_le_of_injective a inj
    simp only [Fintype.card_fin,Fintype.card_coe] at count
    omega
  obtain ⟨i,j,eq,ne⟩ := by simpa only [Function.Injective,not_forall] using notInj
  have same : z i (t i) = z j (t j) := (ha i).trans ((congrArg Subtype.val eq).trans (ha j).symm)
  have bound := (good.2 i j ne _ _ same).1
  have near : G.edist r (z i (t i)) ≤ (k : ENat) :=
    (trace_distance G (hz.1 i) _).trans (by exact_mod_cast bound)
  refine ⟨(a i).val,?_,(a i).property,fun bad ↦ off i (t i) (ha i ▸ bad)⟩
  simpa [rootedBall,← ha i] using near

private def PositiveFamily (K : Finset V) (P : Set (ℕ → V) → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (root : ι → V), (∀ i, root i ∈ K) ∧
    0 < halfFamilyMeasure G root {z | P (Set.range z)}

private theorem PositiveFamily.mono {K : Finset V} {P Q : Set (ℕ → V) → Prop}
    (h : PositiveFamily G K P) (sub : ∀ s, P s → Q s) : PositiveFamily G K Q := by
  obtain ⟨ι,inst,root,roots,pos⟩ := h
  exact ⟨ι,inst,root,roots,pos.trans_le (measure_mono fun _ hz ↦ sub _ hz)⟩

private theorem PositiveFamily.combine {K : Finset V} {P Q R : Set (ℕ → V) → Prop}
    (one : PositiveFamily G K P) (two : PositiveFamily G K Q)
    (join : ∀ A B, P A → Q B → R (A ∪ B)) : PositiveFamily G K R := by
  obtain ⟨ι,instι,root,roots,hp⟩ := one
  obtain ⟨κ,instκ,extra,extras,hq⟩ := two
  letI := instι
  letI := instκ
  let μ := fun i : ι ⊕ κ ↦ halfPathMeasure G (Sum.elim root extra i)
  letI (i : ι ⊕ κ) : IsProbabilityMeasure (μ i) := halfPath_probability G _
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℕ → V)
  have preserve : MeasurePreserving e (halfFamilyMeasure G (Sum.elim root extra))
      ((halfFamilyMeasure G root).prod (halfFamilyMeasure G extra)) :=
    measurePreserving_sumPiEquivProdPi μ
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim root extra,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact roots i
    | inr i => exact extras i
  have pos : 0 < halfFamilyMeasure G (Sum.elim root extra)
      (e ⁻¹' ({z | P (Set.range z)} ×ˢ {z | Q (Set.range z)})) := by
    rw [preserve.measure_preimage_equiv,Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' hq.ne')
  refine pos.trans_le (measure_mono ?_)
  rintro z ⟨a,b⟩
  have eq : Set.range z = Set.range (fun i : ι ↦ z (.inl i)) ∪ Set.range (fun i : κ ↦ z (.inr i)) := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i,rfl⟩
      | inr i => exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩
  change R (Set.range z)
  rw [eq]
  exact join _ _ a b

private def avoidsCut [DecidableEq V] (K S : Finset V) (b : ℕ) (P : Set (ℕ → V)) : Prop :=
  (∀ w ∈ P, ∀ t, w (t+1) ∉ K) ∧
    ∀ T : Finset V, T.card ≤ b → ∃ w ∈ P, ∀ t, w t ∉ S ∪ T

/-- A fixed finite set of independently sampled exterior traces defeats
every cut of size at most two on a positive-measure event. -/
theorem halfFamily_defeats_two_cut [DecidableEq V] (K : Finset V)
    (escape : ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ K \ S,
      0 < halfPathMeasure G r {z | ∀ t, z (t+1) ∉ K ∪ S})
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2) :
    ∃ (ι : Type) (_ : Fintype ι) (root : ι → V), (∀ i, root i ∈ K) ∧
      0 < halfFamilyMeasure G root {z | (∀ i t, z i (t+1) ∉ K) ∧
        ∀ T : Finset V, T.card ≤ 2 → ∃ i, ∀ t, z i t ∉ T} := by
  have solve (b : ℕ) (S : Finset V) (budget : S.card+b ≤ 2) :
      PositiveFamily G K (avoidsCut K S b) := by
    induction b generalizing S with
    | zero =>
      obtain ⟨r,hr,pos⟩ := escape S (by omega)
      obtain ⟨W,base⟩ := halfFamily_localizes_cut G K S r (mem_sdiff.mp hr).2 0 pos transient meeting
      refine ⟨Fin 1,inferInstance,fun _ ↦ r,fun _ ↦ (mem_sdiff.mp hr).1,base.trans_le (measure_mono ?_)⟩
      rintro z ⟨safe,localized⟩
      refine ⟨by rintro _ ⟨i,rfl⟩; exact safe i,fun T small ↦ ?_⟩
      rcases localized T small with ⟨i,hi⟩ | ⟨a,_,ha,_⟩
      · exact ⟨z i,⟨i,rfl⟩,hi⟩
      · have eq : T = ∅ := card_eq_zero.mp (by omega)
        simp [eq] at ha
    | succ b ih =>
      obtain ⟨r,hr,pos⟩ := escape S (by omega)
      obtain ⟨W,base⟩ := halfFamily_localizes_cut G K S r (mem_sdiff.mp hr).2 (b+1) pos transient meeting
      let P (J : Finset V) (A : Set (ℕ → V)) := (∀ w ∈ A, ∀ t, w (t+1) ∉ K) ∧
        ∀ T : Finset V, T.card ≤ b+1 →
          (∃ w ∈ A, ∀ t, w t ∉ S ∪ T) ∨ ∃ a ∈ W \ J, a ∈ T ∧ a ∉ S
      have grow (J : Finset V) : PositiveFamily G K (P J) := by
        induction J using Finset.induction_on with
        | empty =>
          refine ⟨Fin (b+2),inferInstance,fun _ ↦ r,fun _ ↦ (mem_sdiff.mp hr).1,
            base.trans_le (measure_mono ?_)⟩
          rintro z ⟨safe,localized⟩
          refine ⟨by rintro _ ⟨i,rfl⟩; exact safe i,fun T small ↦ ?_⟩
          rcases localized T small with ⟨i,hi⟩ | other
          · exact Or.inl ⟨z i,⟨i,rfl⟩,hi⟩
          · exact Or.inr (by simpa using other)
        | @insert a J _ step =>
          have count := card_insert_le a S
          apply step.combine G (ih (insert a S) (by omega))
          rintro X Y ⟨safe,old⟩ ⟨safe',extra⟩
          refine ⟨fun w hw ↦ hw.elim (safe w) (safe' w),fun T small ↦ ?_⟩
          rcases old T small with ⟨w,hw,good⟩ | ⟨v,hv,vt,vs⟩
          · exact Or.inl ⟨w,Or.inl hw,good⟩
          by_cases eq : v = a
          · subst v
            have count := card_erase_add_one vt
            obtain ⟨w,hw,good⟩ := extra (T.erase a) (by omega)
            refine Or.inl ⟨w,Or.inr hw,fun t bad ↦ good t ?_⟩
            rcases mem_union.mp bad with hs | ht
            · exact mem_union_left _ (mem_insert_of_mem hs)
            · by_cases e : w t = a
              · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
              · exact mem_union_right _ (mem_erase.mpr ⟨e,ht⟩)
          · exact Or.inr ⟨v,mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
              fun h ↦ (mem_insert.mp h).elim eq (mem_sdiff.mp hv).2⟩,vt,vs⟩
      apply (grow W).mono G
      rintro A ⟨safe,localized⟩
      exact ⟨safe,fun T small ↦ (localized T small).resolve_right (by simp)⟩
  obtain ⟨ι,inst,root,roots,pos⟩ := solve 2 ∅ (by simp)
  refine ⟨ι,inst,root,roots,pos.trans_le (measure_mono ?_)⟩
  rintro z ⟨safe,cut⟩
  refine ⟨fun i ↦ safe (z i) ⟨i,rfl⟩,fun T small ↦ ?_⟩
  obtain ⟨_,⟨i,rfl⟩,good⟩ := cut T small
  exact ⟨i,by simpa using good⟩

theorem halfFamily_all_roots_two_cut [DecidableEq V] (K : Finset V)
    (each : ∀ r ∈ K, 0 < halfPathMeasure G r {z | ∀ t, z (t+1) ∉ K})
    (escape : ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ K \ S,
      0 < halfPathMeasure G r {z | ∀ t, z (t+1) ∉ K ∪ S})
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2) :
    ∃ (ι : Type) (_ : Fintype ι) (root : ι → V), (∀ i, root i ∈ K) ∧
      0 < halfFamilyMeasure G root {z | (∀ i t, z i (t+1) ∉ K) ∧
        (∀ T : Finset V, T.card ≤ 2 → ∃ i, ∀ t, z i t ∉ T) ∧
        ∀ r ∈ K, ∃ i, z i 0 = r} := by
  obtain ⟨ι,inst,root,roots,h⟩ := halfFamily_defeats_two_cut G K escape transient meeting
  letI := inst
  let extra (v : K) := v.val
  have pos := halfFamily_append_positive G root extra h
    (fun _ ↦ {z | ∀ t, z (t+1) ∉ K}) (fun v ↦ each v v.property)
  refine ⟨ι ⊕ K,inferInstance,Sum.elim root extra,?_,pos.trans_le (measure_mono_ae ?_)⟩
  · intro i
    cases i with
    | inl i => exact roots i
    | inr i => exact i.property
  filter_upwards [halfFamily_ae_legal G (Sum.elim root extra) transient meeting] with z valid hz
  refine ⟨?_,?_,fun r hr ↦ ⟨.inr ⟨r,hr⟩,(valid.1 (.inr ⟨r,hr⟩)).1⟩⟩
  · intro i t
    cases i with
    | inl i => exact hz.1.1 i t
    | inr i => exact hz.2 i t
  · intro T small
    obtain ⟨i,hi⟩ := hz.1.2 T small
    exact ⟨.inl i,hi⟩

private theorem exterior_reach_of_neighbor [DecidableEq V] (K : Finset V) {u v : V}
    (out : v ∉ K) (edge : G.Adj u v)
    (inf : (G.componentComplMk (K := (K : Set V)) out : Set V).Infinite) :
    Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ K} := by
  let b : {z : V | z ∉ K} := ⟨v,out⟩
  let R := {w | (G.induce {z : V | z ∉ K}).Reachable b w}
  have infinite : R.Infinite := by
    intro fin
    apply inf
    apply (fin.image Subtype.val).subset
    rintro z ⟨hz,eq⟩
    exact ⟨⟨z,hz⟩,(ConnectedComponent.eq.mp eq).symm,rfl⟩
  apply (infinite.image Subtype.val_injective.injOn).mono
  rintro _ ⟨w,⟨p⟩,rfl⟩
  let inc := (Embedding.induce (G := G) {z | z ∉ K}).toHom
  refine ⟨edge.toWalk.append (p.map inc),fun z hz ↦ ?_⟩
  rcases (edge.toWalk.mem_tail_support_append_iff _).mp hz with old | new
  · simpa [Adj.toWalk] using (show z = v → z ∉ K from fun eq ↦ eq.symm ▸ out) (by simpa [Adj.toWalk] using old)
  · have mem := List.mem_of_mem_tail new
    rw [Walk.support_map] at mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact a.property

theorem exists_induced_cycle_positive_samples [DecidableEq V] (conn : G.Connected)
    (cuts : NoFiniteShore G 2) (degrees : ∀ v, 3 ≤ G.degree v)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S})
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      (∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → c.toSubgraph.Adj a b) ∧
      let K := c.support.toFinset
      ∃ (ι : Type) (_ : Fintype ι) (root : ι → V), (∀ i, root i ∈ K) ∧
        0 < halfFamilyMeasure G root {z | (∀ i t, z i (t+1) ∉ K) ∧
          (∀ T : Finset V, T.card ≤ 2 → ∃ i, ∀ t, z i t ∉ T) ∧
          ∀ r ∈ K, ∃ i, z i 0 = r} := by
  obtain ⟨u,c,hc,chord,inf,ext⟩ := exists_induced_cycle_infinite_exterior G conn cuts degrees cyc
  let K := c.support.toFinset
  have eq : (K : Set V) = {z | z ∈ c.support} := by ext; simp [K]
  refine ⟨u,c,hc,chord,halfFamily_all_roots_two_cut G K ?_ ?_ transient meeting⟩
  · intro r hr
    obtain ⟨v,hv,e⟩ := ext r (by simpa [K] using hr)
    have out : v ∉ K := by simpa [K] using hv
    exact escape K r (exterior_reach_of_neighbor G K out e
      ((eq ▸ inf : ∀ C : G.ComponentCompl (K : Set V), (C : Set V).Infinite) _))
  · intro S small
    have tail : c.support.tail.toFinset ⊆ K := fun _ hz ↦
      List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
    have bound := card_le_card tail
    rw [List.toFinset_card_of_nodup hc.support_nodup,List.length_tail,c.length_support] at bound
    have size := hc.three_le_length
    have diff := le_card_sdiff S K
    obtain ⟨r,hr,many⟩ := cuts.infinite_reach_off_roots G K S small (card_pos.mp (by omega))
    exact ⟨r,hr,escape _ _ many⟩

end Erdos64.ExpanderDegreeMoments
