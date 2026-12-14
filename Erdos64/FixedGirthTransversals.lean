import Erdos64.FixedGirthGeneral
import Erdos64.FixedGirthPacking

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph HighEvenGirth
open scoped Classical
universe u

private theorem girth_from_transversal {V W : Type*} [Fintype W]
    {G : SimpleGraph V} (L : ℕ) (X : Finset V)
    (hit : ∀ s, ShortSupport G L s → ∃ x ∈ s, x ∈ X)
    (H : SimpleGraph W) [DecidableRel H.Adj] (f : H →g G) (inj : Function.Injective f)
    (off : ∀ w, f w ∉ X) (dense : Fintype.card W < H.edgeFinset.card) :
    Nonempty W ∧ L ≤ H.girth := by
  classical
  have cyc := not_acyclic_of_excess H (by simpa only [Nat.card_eq_fintype_card,← Set.toFinset_card H.edgeSet] using dense)
  obtain ⟨v,p,hp,len⟩ := H.exists_girth_eq_length.mpr cyc
  refine ⟨⟨v⟩,?_⟩
  by_contra! short
  let w := p.map f
  have small : w.length ≤ L := by simpa [w,← len] using short.le
  obtain ⟨x,hx,mem⟩ := hit _ ⟨f v,w,hp.map inj,small,rfl⟩
  have hs := List.mem_of_mem_tail (List.mem_toFinset.mp hx)
  rw [show w.support = p.support.map f from Walk.support_map ..] at hs
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
  exact off z mem

/-- A transversal of all cycles up to L cannot have a small total
degree after including the high vertices. The two density branches use
the original finite graph order even when vertices have been deleted. -/
theorem large_mass_of_short_transversal (b : ℕ) (hb : 0 < b) :
    ∃ L : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) → ¬ HasPowerCycle G →
    ∀ X Y : Finset V, X ⊆ Y → (∀ v ∉ Y, G.degree v ≤ b) →
      (∀ s, ShortSupport G L s → ∃ x ∈ s, x ∈ X) →
      Fintype.card V ≤ 1000*(∑ v ∈ Y, G.degree v) := by
  classical
  obtain ⟨g₁,subcubic⟩ := fixed_girth_subcubic
  obtain ⟨g₂,above⟩ := fixed_girth_above_three b hb (3/1000) (by norm_num) (by norm_num)
  refine ⟨max g₁ g₂,?_⟩
  intro V _ _ decV G _ minimum avoid X Y sub cap hit
  have ed : decV = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst decV
  by_contra! light
  let S := (↑Y : Set V)ᶜ
  have size : Fintype.card S ≤ Fintype.card V := Fintype.card_le_of_injective _ Subtype.val_injective
  have npos := Fintype.card_pos (α := V)
  have close (H : SimpleGraph S) (f : H →g G) (inj : Function.Injective f) (pow : HasPowerCycle H) : False := by
    obtain ⟨k,hk,v,p,hp,len⟩ := pow
    exact avoid ⟨k,hk,f v,p.map f,hp.map inj,(Walk.length_map ..).trans len⟩
  rcases density_split_after_transversal G minimum Y light with ⟨D,degree,bound⟩|bound
  · let H := (G.deleteEdges D).induce S
    let i := Embedding.induce (G := G.deleteEdges D) S
    let f : H →g G := (Hom.ofLE (G.deleteEdges_le D)).comp i.toHom
    have inj : Function.Injective f := Subtype.val_injective
    change 2993*Fintype.card V < 2000*H.edgeFinset.card at bound
    obtain ⟨non,girth⟩ := girth_from_transversal _ X hit H f inj (fun v hx => v.property (sub hx)) (by omega)
    letI := non
    apply close H f inj
    apply subcubic H ((le_max_left ..).trans girth) _ (by omega)
    intro v
    have upper := Fintype.card_le_of_injective _ (i.mapNeighborSet v).injective
    simp only [card_neighborSet_eq_degree] at upper
    exact upper.trans (by simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using degree v.val)
  · let H := G.induce S
    let i := Embedding.induce (G := G) S
    change 3003*Fintype.card V < 2000*H.edgeFinset.card at bound
    obtain ⟨non,girth⟩ := girth_from_transversal _ X hit H i.toHom i.injective (fun v hx => v.property (sub hx)) (by omega)
    letI := non
    apply close H i.toHom i.injective
    apply above H ((le_max_right ..).trans girth)
    · intro v
      have upper := Fintype.card_le_of_injective _ (i.mapNeighborSet v).injective
      simp only [card_neighborSet_eq_degree] at upper
      exact upper.trans (cap _ v.property)
    · have h : 3003*(Fintype.card S:ℝ) ≤ 2000*H.edgeFinset.card := by
        exact_mod_cast (show 3003*Fintype.card S ≤ 2000*H.edgeFinset.card by omega)
      linarith

/-- The linear packing corollary of Section 4.5, with a common length
cutoff and a single disjoint family on the original vertex set. -/
theorem linear_short_cycle_packing_of_density {D : ℕ} (density : PowerFreeDensity.{u} D) :
    ∃ L : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) → ¬ HasPowerCycle G →
      ∃ P : Finset (Finset V), (∀ s ∈ P, ShortSupport G L s) ∧
        (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ c*Fintype.card V ≤ P.card := by
  classical
  obtain ⟨η,pos,K,inc⟩ := incidence_threshold_of_density density (1/1000) (by norm_num)
  obtain ⟨b,hb,cut⟩ := high_vertex_cutoff.{u} (η/2) (by positivity)
  obtain ⟨g,heavy⟩ := large_mass_of_short_transversal.{u} b hb
  let L := max (K+1) g
  have lPos : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by dsimp [L]; omega)
  refine ⟨L,(η/2)/L,by positivity,?_⟩
  intro V _ _ decV G _ minG avoid
  have eqDec : decV = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst decV
  have deg (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Nat.card (H.neighborSet v) = H.degree v :=
    Nat.card_eq_fintype_card.trans (H.card_neighborSet_eq_degree v)
  obtain ⟨H,sub,minH,ends⟩ := exists_spanning_subgraph_with_degree_three_endpoint
    (G := G) (fun x => deg G x ▸ minG x)
  have m (v) : 3 ≤ H.degree v := deg H v ▸ minH v
  have c (x y) (edge : H.Adj x y) : H.degree x = 3 ∨ H.degree y = 3 := by simpa only [deg] using ends edge
  have free : ¬ HasPowerCycle H := fun ⟨k,hk,v,p,hp,len⟩ =>
    avoid ⟨k,hk,v,p.mapLe sub,hp.mapLe sub,by simpa using len⟩
  let T := Finset.univ.filter fun v => b < H.degree v
  have sizeT := cut H c
  let z := (η/2)*(Fintype.card V:ℝ)
  have nonneg : 0 ≤ z := by dsimp [z]; positivity
  have bound (X : Finset V) (hit : ∀ s, ShortSupport H L s → ∃ x ∈ s, x ∈ X) : ⌊z⌋₊ < X.card := by
    by_contra! small
    let Y := X ∪ T
    have szX := (Nat.cast_le.mpr small).trans (Nat.floor_le nonneg)
    have szY : (Y.card:ℝ) ≤ η*Fintype.card V := by
      have union : (Y.card:ℝ) ≤ X.card+T.card := by exact_mod_cast Finset.card_union_le X T
      change (T.card:ℝ) ≤ z at sizeT
      dsimp only [z] at szX sizeT
      linarith
    have sum := inc H m c free Y szY (fun v p hp => by
      by_contra! short
      let e := Embedding.induce (G := H) (↑Y : Set V)ᶜ
      let w := p.map e.toHom
      have length : w.length ≤ L := (Walk.length_map ..).le.trans (short.trans (by dsimp [L]; omega))
      obtain ⟨x,hx,hX⟩ := hit _ ⟨e v,w,hp.map e.injective,length,rfl⟩
      have hs := List.mem_of_mem_tail (List.mem_toFinset.mp hx)
      rw [show w.support = p.support.map Subtype.val from Walk.support_map ..] at hs
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hs
      exact y.property (Finset.mem_union_left _ hX))
    have cost := heavy H m free X Y Finset.subset_union_left (fun v off =>
      le_of_not_gt (fun h => off (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp,h⟩)))) (fun s hs => by
        obtain ⟨v,p,hp,l,eq⟩ := hs
        exact hit _ ⟨v,p,hp,l.trans (le_max_right ..),eq⟩)
    have realCost : (Fintype.card V:ℝ) ≤ 1000*(∑ v ∈ Y, H.degree v:ℕ) := by exact_mod_cast cost
    linarith
  obtain ⟨P,good,apart,count⟩ := pack_short_cycles_of_transversal_bound H L ⌊z⌋₊ bound
  refine ⟨P,?_,apart,?_⟩
  · intro s hs
    obtain ⟨v,p,hp,len,eq⟩ := good s hs
    refine ⟨v,p.mapLe sub,hp.mapLe sub,by simpa using len,?_⟩
    simpa [Walk.mapLe,Walk.support_map] using eq
  · have sz := Nat.lt_of_floor_lt count
    push_cast at sz
    dsimp only [z] at sz
    rw [div_mul_eq_mul_div,div_le_iff₀ lPos]
    linarith

end Erdos64.FixedOrdinaryGirth
