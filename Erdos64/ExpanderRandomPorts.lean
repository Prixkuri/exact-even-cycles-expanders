import Erdos64.RootNeighborhood
import Erdos64.ExpanderProfileLimit

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology MeasureTheory
open scoped Classical ENNReal

/-- Bounds on the two routes, the forbidden vertices, their position relative
to the root, and the probability of avoidance at every finite horizon. -/
def BoundedEscapeIncrement {V : Type*} (G : SimpleGraph V) [LocallyFinite G] (o : V)
    (D B s : ℕ) : Prop :=
  ∃ (A : Finset V) (u v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length + s ∧
    p.length + q.length ≤ B ∧ A.card ≤ B ∧ (∀ z ∈ A, G.edist o z ≤ (B : ENat)) ∧
    ∀ k, 1 / ((B : ℝ) + 1) ≤ escapeMass G D A u v k

theorem BoundedEscapeIncrement.mono {V : Type*} {G : SimpleGraph V} [LocallyFinite G]
    {o : V} {D B F s : ℕ} (h : BoundedEscapeIncrement G o D B s) (le : B ≤ F) :
    BoundedEscapeIncrement G o D F s := by
  obtain ⟨A,u,v,p,q,hp,hq,sp,sq,len,size,card,rad,mass⟩ := h
  refine ⟨A,u,v,p,q,hp,hq,sp,sq,len,size.trans le,card.trans le,fun z hz ↦
    (rad z hz).trans (by exact_mod_cast le),fun k ↦ ?_⟩
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right le 1)).trans (mass k)

theorem HasEscapeArcs.exists_uniform_bounds {V : Type*} {G : SimpleGraph V} [LocallyFinite G]
    {D : ℕ} (arcs : HasEscapeArcs G D) (conn : G.Connected) (o : V) :
    ∃ (S : Finset ℕ) (B : ℕ), S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧
      ∀ s ∈ S, 0 < s ∧ BoundedEscapeIncrement G o D B s := by
  classical
  obtain ⟨S,ne,gcd,all⟩ := arcs
  have each (s) (hs : s ∈ S) : ∃ B, BoundedEscapeIncrement G o D B s := by
    obtain ⟨_,A,u,v,p,q,hp,hq,sp,sq,len,δ,pos,mass⟩ := all s hs
    obtain ⟨N,hn⟩ := exists_nat_one_div_lt pos
    let r (z : V) := ((conn.preconnected o z).some).length
    let B := max (max (p.length + q.length) A.card) (max (A.sup r) N)
    have nr : N ≤ B := (le_max_right ..).trans (le_max_right ..)
    refine ⟨B,A,u,v,p,q,hp,hq,sp,sq,len,(le_max_left ..).trans (le_max_left ..),
      (le_max_right ..).trans (le_max_left ..),?_,?_⟩
    · intro z hz
      have bound : r z ≤ B := (Finset.le_sup hz).trans ((le_max_left ..).trans (le_max_right ..))
      exact ((conn.preconnected o z).some).edist_le.trans (by exact_mod_cast bound)
    · intro k
      exact (one_div_le_one_div_of_le (by positivity : (0:ℝ) < N + 1)
        (by exact_mod_cast Nat.add_le_add_right nr 1)).trans (hn.le.trans (mass k))
  choose! b hb using each
  exact ⟨S,S.sup b,ne,gcd,fun s hs ↦ ⟨(all s hs).1,(hb s hs).mono (Finset.le_sup hs)⟩⟩

/-- Countably indexed cylinder tests. A type qualifies when it has a realization
with all specified bounded increments. No graph-valued selection is required. -/
noncomputable def portBallTypes (D B : ℕ) (S : Finset ℕ) (r : ℕ) :
    Finset (RootedGraphType (rootedBallBound D r)) :=
  univ.filter fun a ↦ ∃ g : RootedLimitSample, g.hasBallType r a ∧
    ∃ lf : g.graph.LocallyFinite, letI := lf
      ∀ s ∈ S, 0 < s ∧ BoundedEscapeIncrement g.graph g.root D B s

def portCylinder {D : ℕ} (sample : RootedBallProfile D → RootedLimitSample)
    (B : ℕ) (S : Finset ℕ) (r : ℕ) : Set (RootedBallProfile D) :=
  ⋃ a ∈ portBallTypes D B S r, {x | (sample x).hasBallType r a}

open private representative_ball_iso from Erdos64.ExpanderRootedGraphLimit

private theorem hasBallType_of_approximation {n : ℕ → ℕ} {g : RootedLimitSample} {D : ℕ}
    {H : ∀ i, SimpleGraph (Fin (n i))} (cap : ∀ i v, (H i).degree v ≤ D)
    {o : ∀ i, Fin (n i)} (loc : RootedLocallyConverges g.graph g.root H o) (r : ℕ) :
    ∃ a : RootedGraphType (rootedBallBound D r), g.hasBallType r a := by
  obtain ⟨N,matchBall⟩ := loc r
  obtain ⟨e,he⟩ := matchBall N le_rfl
  obtain ⟨f,hf⟩ := representative_ball_iso (H N) (cap N) (o N) r rfl
  refine ⟨_,e.symm.comp f.symm,?_⟩
  change e.symm (f.symm _) = _
  rw [← hf,RelIso.symm_apply_apply]
  exact e.toEquiv.symm_apply_eq.mpr (Subtype.ext he.symm)

/-- One fixed parameter pair has a common positive measurable mass at all
radii in the very same subsequential limit of the eligible finite graphs. -/
theorem exists_positive_port_cylinders_of_heat_envelope {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {η : ℝ}
    (ηpos : 0 < η) (orders : Tendsto n atTop atTop)
    (cap : ∀ i u, (H i).degree u ≤ D) (minimum : ∀ i u, 3 ≤ (H i).degree u)
    (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (density : ∀ i, η * n i ≤
      ({u | RootOnShortCycle (H i) u m₀} : Set (Fin (n i))).ncard)
    {error envelope : ℕ → ℝ} (vanishes : Tendsto error atTop (𝓝 0))
    (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t))
    (heat : ∀ i t u v, (lazyKernel (H i) D ^ t) u v ≤ error i + envelope t) :
    ∃ (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D))
      (sample : RootedBallProfile D → RootedLimitSample)
      (cap : ∀ i v, (H i).degree v ≤ D) (S : Finset ℕ) (B : ℕ),
      StrictMono f ∧ IsProbabilityMeasure μ ∧ S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧
      (∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
        Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
          (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) ∧
      MeasurableSet (⋂ r, portCylinder sample B S r) ∧ 0 < μ (⋂ r, portCylinder sample B S r) := by
  classical
  obtain ⟨f,μ,sample,mono,prob,marg,properties,_,lower⟩ :=
    exists_random_eligible_limit_with_heat_envelope H cap minimum orders conn deleted density vanishes heat
  letI := prob
  let E (i : Finset ℕ × ℕ) : Set (RootedBallProfile D) :=
    if i.1.Nonempty ∧ (i.1.gcd id = 1 ∨ i.1.gcd id = 2) then ⋂ r, portCylinder sample i.2 i.1 r else ∅
  let T := {x | RootOnShortCycle (sample x).graph (sample x).root m₀}
  have positive : 0 < μ T := by
    by_contra! no
    rw [show μ T = 0 by exact le_antisymm no (zero_le _)] at lower
    simpa using (ηpos.trans_le lower)
  have cover : T ≤ᵐ[μ] ⋃ i, E i := by
    filter_upwards [properties] with x hx cyc
    obtain ⟨o,loc,shore,lf,deg,heat⟩ := hx
    let g := sample x
    letI : g.graph.LocallyFinite := lf
    haveI : Nonempty g.vertices := ⟨g.root⟩
    haveI : Infinite g.vertices := by
      by_contra! fin
      letI := Fintype.ofFinite g.vertices
      obtain ⟨_,_,v,no,-⟩ := shore ∅ univ (by simp) (by simp) univ_nonempty
      exact no (mem_univ v)
    obtain ⟨a,c,hc,_,_⟩ := cyc
    have dpos := (deg g.root).1.trans (deg g.root).2
    have control := WalkTailControl.of_summable g.graph g.connected (by omega : 0 < D)
      (fun u ↦ (deg u).2) nn summable heat
    have arcs := hasEscapeArcs_of_tail_control_of_finite_rooted_two_paths g.graph
      finiteRootedTwoPathTarget g.connected deg ⟨a,c,hc⟩ shore control
    obtain ⟨S,B,ne,gcd,hs⟩ := arcs.exists_uniform_bounds g.connected g.root
    apply Set.mem_iUnion.mpr
    refine ⟨(S,B),?_⟩
    simp only [E,ne,gcd,and_self,if_true,Set.mem_iInter]
    intro r
    obtain ⟨a,ha⟩ := hasBallType_of_approximation (fun i ↦ cap (f i)) loc r
    apply Set.mem_iUnion₂.mpr
    refine ⟨a,?_,ha⟩
    exact mem_filter.mpr ⟨mem_univ _,g,ha,lf,hs⟩
  have posUnion := positive.trans_le (measure_mono_ae cover)
  have somePos : ∃ i, 0 < μ (E i) := by
    by_contra! no
    exact posUnion.ne' (measure_iUnion_null (fun i ↦ le_antisymm (no i) (zero_le _)))
  obtain ⟨⟨S,B⟩,good⟩ := somePos
  by_cases ok : S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2)
  · refine ⟨f,μ,sample,cap,S,B,mono,prob,ok.1,ok.2,marg,?_,by simpa [E,ok] using good⟩
    exact MeasurableSet.iInter (fun r ↦ (portBallTypes D B S r).finite_toSet.measurableSet_biUnion
      (fun a _ ↦ (marg r a).1))
  · simp [E,ok] at good

theorem exists_positive_port_cylinders {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hpos : 0 < h) (ηpos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D))
      (sample : RootedBallProfile D → RootedLimitSample)
      (cap : ∀ i v, (H i).degree v ≤ D) (S : Finset ℕ) (B : ℕ),
      StrictMono f ∧ IsProbabilityMeasure μ ∧ S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧
      (∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
        Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
          (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) ∧
      MeasurableSet (⋂ r, portCylinder sample B S r) ∧ 0 < μ (⋂ r, portCylinder sample B S r) := by
  have degrees (i : ℕ) (u : Fin (n i)) : 3 ≤ (H i).degree u ∧ (H i).degree u ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact (eligible i).2.2.2.1 u
  have dp : 0 < D := by
    have bound := degrees 0 (Classical.arbitrary _)
    exact lt_of_lt_of_le (by decide : 0 < 3) (bound.1.trans bound.2)
  obtain ⟨ρp,ρlt⟩ := mixingRate_pos_lt_one dp hpos
  have vanishes : Tendsto (fun i ↦ 1/(n i : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp orders)
  apply exists_positive_port_cylinders_of_heat_envelope H ηpos orders
    (fun i u ↦ (degrees i u).2) (fun i u ↦ (degrees i u).1)
    (fun i ↦ (eligible i).2.1) (fun i ↦ (eligible i).2.2.1) (fun i ↦ (eligible i).2.2.2.2.2)
    vanishes (fun t ↦ pow_nonneg ρp.le t) (summable_weighted_geometric ρp.le ρlt)
  intro i t u v
  have bound := (le_abs_self _).trans ((eligible i).pointwise_mixing hpos t u v)
  linarith

/-- Positive avoidance for the first k steps of arbitrary longer independent
walks, together with both actual routes in the finite ambient graph. -/
def FiniteWindowIncrement {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (D B s k : ℕ) : Prop :=
  ∃ (A : Finset V) (u v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length + s ∧
    p.length + q.length ≤ B ∧ A.card ≤ B ∧ (∀ z ∈ A, G.edist o z ≤ (B : ENat)) ∧
    ∀ n m, k ≤ n → k ≤ m → 1 / ((B : ℝ) + 1) ≤ twoWalkMean (lazyKernel G D) n m u v
      (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys))

open private walk_in_rootedBall rootedBallIso_edist_le from Erdos64.ExpanderEscapeArcs

theorem BoundedEscapeIncrement.transfer {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [LocallyFinite G] {H : SimpleGraph W} [DecidableRel H.Adj]
    {o : V} {w : W} {D B s k : ℕ} (inc : BoundedEscapeIncrement G o D B s)
    (e : G.induce (rootedBall G o (B+B+k)) ≃g H.induce (rootedBall H w (B+B+k)))
    (he : (e ⟨o,by simp [rootedBall]⟩ : W) = w) : FiniteWindowIncrement H w D B s k := by
  classical
  obtain ⟨A,u,v,p,q,hp,hq,sp,sq,len,size,card,rad,mass⟩ := inc
  let T := rootedBall G o (B+B+k)
  let src := SimpleGraph.Embedding.induce (G := G) T
  let dst := (SimpleGraph.Embedding.induce (G := H) _).comp e.toEmbedding
  have sub (z) (hz : z ∈ A) : z ∈ T := (rad z hz).trans (by exact_mod_cast (by omega : B ≤ B+B+k))
  let F := A.subtype (· ∈ T)
  have srcEq : F.map (Function.Embedding.subtype T) = A := by
    ext z
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact Finset.mem_subtype.mp ha
    · intro hz
      exact ⟨⟨z,sub z hz⟩,Finset.mem_subtype.mpr hz,rfl⟩
  have cf : F.card = A.card := by rw [← srcEq,card_map]
  have hu := sp u p.start_mem_support
  have hv := sp v p.end_mem_support
  let u' : T := ⟨u,sub _ hu⟩
  let v' : T := ⟨v,sub _ hv⟩
  let E := F.map dst.toEmbedding
  have route (l : G.Walk u v) (hl : l.IsPath) (sl : ∀ z ∈ l.support, z ∈ A) (bl : l.length ≤ B) :
      ∃ t : H.Walk (dst u') (dst v'), t.IsPath ∧ t.length = l.length ∧ ∀ z ∈ t.support, z ∈ E := by
    have room : G.edist o u + (l.length : ENat) ≤ ((B+B+k : ℕ) : ENat) := by
      exact (add_le_add (rad u hu) (by exact_mod_cast bl : (l.length : ENat) ≤ B)).trans
        (by simp only [Nat.cast_add]; exact le_self_add)
    obtain ⟨b,hb⟩ := walk_in_rootedBall l room u'.property v'.property
    have simple : b.IsPath := (Walk.map_isPath_iff_of_injective src.injective).mp
      (show (b.map src.toHom).IsPath by rw [show b.map src.toHom = l from hb]; exact hl)
    refine ⟨b.map dst.toHom,Walk.map_isPath_of_injective dst.injective simple,?_,?_⟩
    · simpa using congrArg Walk.length hb
    · intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      apply Finset.mem_map.mpr
      refine ⟨a,Finset.mem_subtype.mpr (sl a.val ?_),rfl⟩
      rw [← hb,Walk.support_map]
      exact List.mem_map.mpr ⟨a,ha,rfl⟩
  obtain ⟨p',hp',lp,sp'⟩ := route p hp sp (by omega)
  obtain ⟨q',hq',lq,sq'⟩ := route q hq sq (by omega)
  refine ⟨E,_,_,p',q',hp',hq',sp',sq',by omega,by omega,by simpa [E,cf] using card,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    exact (rootedBallIso_edist_le e he a).trans (rad _ (Finset.mem_subtype.mp ha))
  · intro n m hn hm
    have room (z : T) (hz : z.val ∈ A) : G.edist o z.val + (k : ENat) ≤ ((B+B+k : ℕ) : ENat) := by
      simp only [Nat.cast_add]
      exact add_le_add_right ((rad _ hz).trans le_self_add) _
    have eq := escapeMass_eq_finiteWindow_of_rootedBallIso G H e he D F
      (room u' hu) (room v' hv) hn hm
    change escapeMass G D (F.map (Function.Embedding.subtype T)) u v k = _ at eq
    rw [srcEq] at eq
    exact (mass k).trans_eq eq

theorem finiteWindowIncrement_of_portBallType {V : Type*} [Fintype V]
    (H : SimpleGraph V) {D B k : ℕ} (cap : ∀ v, H.degree v ≤ D)
    [DecidableEq V] (w : V) {S : Finset ℕ} (ht : rootedBallType H cap w (B+B+k) ∈ portBallTypes D B S (B+B+k)) :
    ∀ s ∈ S, 0 < s ∧ FiniteWindowIncrement H w D B s k := by
  classical
  let a := rootedBallType H cap w (B+B+k)
  have qual : ∃ g : RootedLimitSample, g.hasBallType (B+B+k) a ∧
      ∃ lf : g.graph.LocallyFinite, letI := lf
        ∀ s ∈ S, 0 < s ∧ BoundedEscapeIncrement g.graph g.root D B s := (mem_filter.mp ht).2
  obtain ⟨g,⟨j,hj⟩,lf,all⟩ := qual
  letI := lf
  obtain ⟨i,hi⟩ := representative_ball_iso H cap w (B+B+k) (a := a) rfl
  intro s hs
  refine ⟨(all s hs).1,(all s hs).2.transfer (i.symm.comp j.symm) ?_⟩
  change (i.symm (j.symm _) : V) = w
  rw [← hj,RelIso.symm_apply_apply,← hi,RelIso.symm_apply_apply]

private theorem uniformRootBallMass_sum_types {V : Type*} [Fintype V] (H : SimpleGraph V)
    {D r : ℕ} (cap : ∀ v, H.degree v ≤ D) (A : Finset (RootedGraphType (rootedBallBound D r))) :
    ∑ a ∈ A, uniformRootBallMass H cap r a =
      ((univ.filter (fun o ↦ rootedBallType H cap o r ∈ A)).card : ℝ) / Fintype.card V := by
  classical
  unfold uniformRootBallMass
  rw [sum_comm (s := A)]
  simp_rw [sum_ite_eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]

open private RootedLimitSample.ballType_unique from Erdos64.ExpanderRandomRootedLimit

/-- A fixed positive fraction of finite roots sees every selected increment
within the common radius. The threshold on the subsequence may depend on k;
the density, the size bound, and the escape probability do not. -/
theorem dense_finite_window_increments_of_port_cylinders {n : ℕ → ℕ}
    [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i))) {D : ℕ}
    (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D)) [IsProbabilityMeasure μ]
    (sample : RootedBallProfile D → RootedLimitSample)
    (cap : ∀ i v, (H i).degree v ≤ D) (S : Finset ℕ) (B : ℕ)
    (marg : ∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
      Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
        (𝓝 (μ {x | (sample x).hasBallType r a}).toReal))
    (pos : 0 < μ (⋂ r, portCylinder sample B S r)) :
    ∃ δ > 0, ∀ k, ∀ᶠ i in atTop,
      δ * n (f i) ≤ ((univ.filter (fun w ↦
        ∀ s ∈ S, 0 < s ∧ FiniteWindowIncrement (H (f i)) w D B s k)).card : ℝ) := by
  classical
  let P := ⋂ r, portCylinder sample B S r
  have p : 0 < (μ P).toReal := ENNReal.toReal_pos pos.ne' (measure_ne_top μ P)
  refine ⟨(μ P).toReal/2,half_pos p,fun k ↦ ?_⟩
  let r := B+B+k
  let A := portBallTypes D B S r
  let E (a : RootedGraphType (rootedBallBound D r)) := {x | (sample x).hasBallType r a}
  have dis : (↑A : Set _).PairwiseDisjoint E := by
    intro a _ b _ neq
    exact Set.disjoint_left.mpr fun x ha hb ↦ neq (RootedLimitSample.ballType_unique (sample x) ha hb)
  have lower : (μ P).toReal ≤ ∑ a ∈ A,(μ (E a)).toReal := by
    have sub : P ⊆ ⋃ a ∈ A,E a := Set.iInter_subset (fun j ↦ portCylinder sample B S j) r
    have hh := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono sub)
    rwa [measure_biUnion_finset dis (fun a _ ↦ (marg r a).1),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)] at hh
  have conv := tendsto_finset_sum A (fun a _ ↦ (marg r a).2)
  filter_upwards [conv.eventually_const_lt ((half_lt_self p).trans_le lower)] with i hi
  rw [uniformRootBallMass_sum_types] at hi
  have denom : (0:ℝ) < Fintype.card (Fin (n (f i))) := by exact_mod_cast Fintype.card_pos
  have sub : (univ.filter (fun o ↦ rootedBallType (H (f i)) (cap (f i)) o r ∈ A)) ⊆
      (univ.filter (fun w ↦ ∀ s ∈ S, 0 < s ∧ FiniteWindowIncrement (H (f i)) w D B s k)) := by
    intro o ho
    exact mem_filter.mpr ⟨mem_univ _,finiteWindowIncrement_of_portBallType _ _ _ (mem_filter.mp ho).2⟩
  have count : ((univ.filter (fun o ↦ rootedBallType (H (f i)) (cap (f i)) o r ∈ A)).card : ℝ) ≤ _ :=
    Nat.cast_le.mpr (Finset.card_le_card sub)
  simpa only [Fintype.card_fin] using ((lt_div_iff₀ denom).mp hi).le.trans count

theorem exists_dense_finite_window_increments {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hpos : 0 < h) (ηpos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (δ : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ 0 < δ ∧ ∀ k, ∀ᶠ i in atTop,
        δ * n (f i) ≤ ((univ.filter (fun w ↦
          ∀ s ∈ S, 0 < s ∧ FiniteWindowIncrement (H (f i)) w D B s k)).card : ℝ) := by
  classical
  obtain ⟨f,μ,sample,cap,S,B,mono,prob,ne,gcd,marg,_,pos⟩ :=
    exists_positive_port_cylinders H hpos ηpos orders eligible
  letI := prob
  obtain ⟨δ, δpos, all⟩ := dense_finite_window_increments_of_port_cylinders H
    f μ sample cap S B marg pos
  exact ⟨f,S,B,δ,mono,ne,gcd,δpos,all⟩

/-- The sampled vertex is the starting endpoint of the short arc itself. -/
def FinitePortAt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (D B s k : ℕ) : Prop :=
  ∃ (A : Finset V) (v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length + s ∧
    p.length + q.length ≤ B ∧ A.card ≤ B ∧
    ∀ n m, k ≤ n → k ≤ m → 1 / ((B : ℝ) + 1) ≤ twoWalkMean (lazyKernel G D) n m u v
      (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys))

open private ballFinset mem_ballFinset card_ballFinset_le from Erdos64.ExpanderRootedBallLaws

private theorem count_port_centers {V : Type*} [Fintype V] (G : SimpleGraph V) {D B k : ℕ}
    (cap : ∀ z, G.degree z ≤ D) [DecidableEq V] {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) :
    (univ.filter (fun w ↦ ∀ t ∈ S, 0 < t ∧ FiniteWindowIncrement G w D B t k)).card ≤
      (univ.filter (fun u ↦ FinitePortAt G u D B s k)).card * rootedBallBound D B := by
  classical
  let P := univ.filter (fun u ↦ FinitePortAt G u D B s k)
  have cover : univ.filter (fun w ↦ ∀ t ∈ S, 0 < t ∧ FiniteWindowIncrement G w D B t k) ⊆
      P.biUnion (fun u ↦ ballFinset G u B) := by
    intro w hw
    obtain ⟨A,u,v,p,q,hp,hq,sp,sq,len,size,card,rad,mass⟩ := ((mem_filter.mp hw).2 s hs).2
    apply mem_biUnion.mpr
    refine ⟨u,mem_filter.mpr ⟨mem_univ _,A,v,p,q,hp,hq,sp,sq,len,size,card,mass⟩,?_⟩
    exact mem_ballFinset.mpr ((G.edist_comm ..) ▸ rad u (sp _ p.start_mem_support))
  apply (card_le_card cover).trans
  apply (card_biUnion_le ..).trans
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := P) (fun u _ ↦ card_ballFinset_le G cap u B))

/-- The finite uniform root itself is a suitable endpoint with positive density,
separately for each increment. The same density works for all finite windows. -/
theorem dense_finite_ports_of_window_increments {n : ℕ → ℕ}
    [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i))) {D : ℕ}
    (cap : ∀ i u, (H i).degree u ≤ D) (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) {δ : ℝ}
    (pos : 0 < δ) (all : ∀ k, ∀ᶠ i in atTop,
      δ * n (f i) ≤ ((univ.filter (fun w ↦
        ∀ s ∈ S, 0 < s ∧ FiniteWindowIncrement (H (f i)) w D B s k)).card : ℝ)) :
    ∃ δ' > 0, (∀ s ∈ S, 0 < s) ∧ ∀ k, ∀ᶠ i in atTop,
      ∀ s ∈ S, δ' * n (f i) ≤ ((univ.filter (fun u ↦ FinitePortAt (H (f i)) u D B s k)).card : ℝ) := by
  classical
  have cpos : 0 < rootedBallBound D B := by cases B <;> simp [rootedBallBound]
  have cpos' : (0:ℝ) < rootedBallBound D B := by exact_mod_cast cpos
  have spos (s) (hs : s ∈ S) : 0 < s := by
    obtain ⟨i,hi⟩ := (all 0).exists
    have npos : 0 < n (f i) := Fin.pos (Classical.arbitrary (Fin (n (f i))))
    have count := (mul_pos pos (Nat.cast_pos.mpr npos)).trans_le hi
    obtain ⟨w,hw⟩ := card_pos.mp (Nat.cast_pos.mp count)
    exact ((mem_filter.mp hw).2 s hs).1
  refine ⟨δ / rootedBallBound D B,div_pos pos cpos',spos,fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro s hs
  have bound := count_port_centers (H (f i)) (B := B) (k := k) (cap (f i)) hs
  rw [div_mul_eq_mul_div,div_le_iff₀ cpos']
  exact hi.trans (by exact_mod_cast bound)

theorem exists_dense_finite_ports {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hpos : 0 < h) (ηpos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (δ : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < δ ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, δ * n (f i) ≤ ((univ.filter (fun u ↦ FinitePortAt (H (f i)) u D B s k)).card : ℝ) := by
  classical
  obtain ⟨f,S,B,δ,mono,ne,gcd,pos,all⟩ := exists_dense_finite_window_increments H hpos ηpos orders eligible
  have cap (i) (z) : (H i).degree z ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact ((eligible i).2.2.2.1 z).2
  obtain ⟨δ',δpos,spos,dense⟩ := dense_finite_ports_of_window_increments H cap f S B pos all
  exact ⟨f,S,B,δ',mono,ne,gcd,spos,δpos,dense⟩

theorem exists_dense_finite_ports_of_heat_envelope {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {η : ℝ}
    (ηpos : 0 < η) (orders : Tendsto n atTop atTop)
    (cap : ∀ i u, (H i).degree u ≤ D) (minimum : ∀ i u, 3 ≤ (H i).degree u)
    (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (density : ∀ i, η * n i ≤
      ({u | RootOnShortCycle (H i) u m₀} : Set (Fin (n i))).ncard)
    {error envelope : ℕ → ℝ} (vanishes : Tendsto error atTop (𝓝 0))
    (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t))
    (heat : ∀ i t u v, (lazyKernel (H i) D ^ t) u v ≤ error i + envelope t) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (δ : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < δ ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, δ * n (f i) ≤ ((univ.filter (fun u ↦ FinitePortAt (H (f i)) u D B s k)).card : ℝ) := by
  obtain ⟨f,μ,sample,cap',S,B,mono,prob,ne,gcd,marg,_,pos⟩ :=
    exists_positive_port_cylinders_of_heat_envelope H ηpos orders
      cap minimum conn deleted density vanishes nn summable heat
  letI := prob
  obtain ⟨δ,δpos,all⟩ :=
    dense_finite_window_increments_of_port_cylinders H f μ sample cap' S B marg pos
  obtain ⟨δ',δpos',spos,dense⟩ := dense_finite_ports_of_window_increments H cap f S B δpos all
  exact ⟨f,S,B,δ',mono,ne,gcd,spos,δpos',dense⟩

/-- For the power profile with dimension greater than four, every selected
increment has positive density at its actual starting endpoint, uniformly
in the fixed time horizon along the same subsequence. -/
theorem exists_dense_finite_ports_of_power_profile
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {η κ δ : ℝ}
    (ηpos : 0 < η) (kp : 0 < κ) (δp : 0 < δ) (dim : 4*δ < 1)
    (orders : Tendsto n atTop atTop)
    (cap : ∀ i u, (H i).degree u ≤ D) (minimum : ∀ i u, 3 ≤ (H i).degree u)
    (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (density : ∀ i, η * n i ≤
      ({u | RootOnShortCycle (H i) u m₀} : Set (Fin (n i))).ncard)
    (profiles : ∀ i, EdgeExpansionProfile (H i) (powerExpansionProfile κ δ)) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, ε * n (f i) ≤ ((univ.filter (fun u ↦ FinitePortAt (H (f i)) u D B s k)).card : ℝ) := by
  let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
  let e := 2*δ
  let envelope (t : ℕ) := (1+e*γ*(t/2 : ℕ))^(-1/e)
  have dp : 0 < D := lt_of_lt_of_le (by decide : 0 < 3)
    ((minimum 0 (Classical.arbitrary _)).trans (cap 0 (Classical.arbitrary _)))
  have ep : 0 < e := by dsimp [e]; positivity
  have γp : 0 < γ := by dsimp [γ]; positivity
  have large : 2 < 1/e := (lt_div_iff₀ ep).mpr (by dsimp [e]; linarith)
  have summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t) := by
    simpa only [envelope, neg_div] using power_profile_heat_tail_summable (mul_pos ep γp) large
  have inv : Tendsto (fun i ↦ (n i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp orders)
  have vanish : Tendsto (fun i ↦ 10/(n i : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul 10
  refine exists_dense_finite_ports_of_heat_envelope H ηpos orders cap minimum conn deleted density
    vanish (fun t ↦ by dsimp [envelope]; positivity) summable ?_
  intro i t u v
  simpa only [Fintype.card_fin] using
    (power_profile_heat_bound (H i) kp δp (by linarith) dp (cap i) (profiles i) u v t)

end Erdos64.ExpanderExactCycles
