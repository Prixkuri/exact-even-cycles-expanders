import Erdos64.ExpanderDegreeWalkLimit
import Erdos64.ExpanderShorePaths

namespace Erdos64.ExpanderDegreeMoments

open MeasureTheory Filter
open scoped Classical ENNReal

/-- If each of finitely many time-pair sets is almost surely finite, any
positive-mass event retains positive mass after a common deterministic cutoff. -/
theorem exists_common_meeting_cutoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (pairs : Finset ι) (meet : ι → Ω → ℕ × ℕ → Prop)
    (finite : ∀ j ∈ pairs, ∀ᵐ ω ∂μ, Set.Finite {p | meet j ω p})
    {E : Set Ω} (positive : 0 < μ E) :
    ∃ k : ℕ, 0 < μ {ω | ω ∈ E ∧ ∀ j ∈ pairs, ∀ p, meet j ω p → p.1 ≤ k ∧ p.2 ≤ k} := by
  classical
  have all : ∀ᵐ ω ∂μ, ∀ j ∈ pairs, Set.Finite {p | meet j ω p} := by
    have h : ∀ j : pairs, ∀ᵐ ω ∂μ, Set.Finite {p | meet j ω p} :=
      fun j ↦ finite j j.property
    filter_upwards [ae_all_iff.mpr h] with ω ok
    exact fun j hj ↦ ok ⟨j,hj⟩
  let safe (k : ℕ) : Set Ω := {ω | ω ∈ E ∧ ∀ j ∈ pairs, ∀ p, meet j ω p → p.1 ≤ k ∧ p.2 ≤ k}
  have covered : ∀ᵐ ω ∂μ, ω ∈ E → ω ∈ ⋃ k, safe k := by
    filter_upwards [all] with ω ok mem
    let P : Finset (ℕ × ℕ) := pairs.biUnion (fun j ↦ if h : j ∈ pairs then (ok j h).toFinset else ∅)
    refine Set.mem_iUnion.mpr ⟨P.sup (fun p ↦ max p.1 p.2),mem,?_⟩
    intro j hj p hp
    have inside : p ∈ P := by
      apply Finset.mem_biUnion.mpr
      exact ⟨j,hj,by simpa [dif_pos hj] using hp⟩
    have bound := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) inside
    exact ⟨(le_max_left _ _).trans bound,(le_max_right _ _).trans bound⟩
  by_contra absent
  have null (k : ℕ) : μ (safe k) = 0 := le_antisymm
    (le_of_not_gt (fun h ↦ absent ⟨k,h⟩)) bot_le
  have zero : μ (⋃ k, safe k) = 0 := measure_iUnion_null null
  exact positive.not_ge (zero ▸ measure_mono_ae covered)

section Walk
open SimpleGraph

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]

/-- Two independent walks can simultaneously avoid the forbidden set forever
and have all their meetings in a fixed finite rectangle with positive probability. -/
theorem halfPath_pair_escape_cutoff (u v : V) (A : Finset V)
    (left : 0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ A})
    (right : 0 < halfPathMeasure G v {z | ∀ i, z (i+1) ∉ A})
    (finite : ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v),
      Set.Finite {p : ℕ × ℕ | z.1 p.1 = z.2 p.2}) :
    ∃ k : ℕ, 0 < ((halfPathMeasure G u).prod (halfPathMeasure G v))
      {z | (∀ i, z.1 (i+1) ∉ A) ∧ (∀ i, z.2 (i+1) ∉ A) ∧
        ∀ s t, z.1 s = z.2 t → s ≤ k ∧ t ≤ k} := by
  letI := halfPath_probability G u
  letI := halfPath_probability G v
  let E : Set (ℕ → V) := {z | ∀ i, z (i+1) ∉ A}
  have positive : 0 < ((halfPathMeasure G u).prod (halfPathMeasure G v)) (E ×ˢ E) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero left.ne' right.ne')
  have h := exists_common_meeting_cutoff ({()} : Finset Unit)
    (fun _ (z : (ℕ → V) × (ℕ → V)) (p : ℕ × ℕ) ↦ z.1 p.1 = z.2 p.2)
    (fun _ _ ↦ finite) positive
  obtain ⟨k,hk⟩ := h
  refine ⟨k, hk.trans_le (measure_mono ?_)⟩
  rintro z ⟨⟨a,b⟩,meet⟩
  exact ⟨a,b,fun s t eq ↦ meet () (Finset.mem_singleton_self _) (s,t) eq⟩

open ExpanderExactCycles in
theorem halfPath_two_shore_escape [DecidableEq V] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S})
    (finite : ∀ᵐ z ∂(halfPathMeasure G x).prod (halfPathMeasure G y),
      Set.Finite {p : ℕ × ℕ | z.1 p.1 = z.2 p.2}) :
    ∃ k : ℕ, 0 < ((halfPathMeasure G x).prod (halfPathMeasure G y))
      {z | (∀ i, z.1 (i+1) ∉ insert x (insert y B)) ∧
        (∀ i, z.2 (i+1) ∉ insert x (insert y B)) ∧
        ∀ s t, z.1 s = z.2 t → s ≤ k ∧ t ≤ k} := by
  obtain ⟨u,hu,fu,left⟩ := shore.infinite_external_reach noShore {y} (by simp)
  obtain ⟨v,hv,fv,right⟩ := shore.infinite_external_reach noShore {x} (by simp)
  have ux := hu.resolve_right (by simpa using fu)
  have vy := hv.resolve_left (by simpa using fv)
  subst u
  subst v
  apply halfPath_pair_escape_cutoff G x y _ _ _ finite
  · exact escape _ _ (by simpa [Finset.union_comm] using left)
  · exact escape _ _ (by simpa [Finset.union_comm,Finset.insert_comm x y] using right)

/-- A positive joint event supplies actual legal paths with disjoint tails.
The cutoff also prevents each tail from hitting the other walk's prefix. -/
theorem exists_escaping_pair_traces (u v : V) (A : Finset V)
    (transient : ∀ w, ∀ᵐ z ∂halfPathMeasure G w, z 0 = w ∧
      (∀ i, z i = z (i+1) ∨ G.Adj (z i) (z (i+1))) ∧
      ∀ S : Finset V, ∃ k : ℕ, ∀ t > k, z t ∉ S)
    (left : 0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ A})
    (right : 0 < halfPathMeasure G v {z | ∀ i, z (i+1) ∉ A})
    (finite : ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v),
      Set.Finite {p : ℕ × ℕ | z.1 p.1 = z.2 p.2}) :
    ∃ (x y : ℕ → V) (k : ℕ), x 0 = u ∧ y 0 = v ∧
      (∀ i, x i = x (i+1) ∨ G.Adj (x i) (x (i+1))) ∧
      (∀ i, y i = y (i+1) ∨ G.Adj (y i) (y (i+1))) ∧
      (∀ i, x (i+1) ∉ A ∧ y (i+1) ∉ A) ∧
      (∀ S : Finset V, ∃ j : ℕ, ∀ t > j, x t ∉ S ∧ y t ∉ S) ∧
      ∀ s t, k < s ∨ k < t → x s ≠ y t := by
  letI := halfPath_probability G u
  letI := halfPath_probability G v
  obtain ⟨k,positive⟩ := halfPath_pair_escape_cutoff G u v A left right finite
  have first := (Measure.quasiMeasurePreserving_fst (ν := halfPathMeasure G v)).ae (transient u)
  have second := (Measure.quasiMeasurePreserving_snd (μ := halfPathMeasure G u)).ae (transient v)
  by_contra absent
  have outside : ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v),
      ¬ ((∀ i, z.1 (i+1) ∉ A) ∧ (∀ i, z.2 (i+1) ∉ A) ∧
        ∀ s t, z.1 s = z.2 t → s ≤ k ∧ t ≤ k) := by
    filter_upwards [first,second] with z hx hy both
    obtain ⟨sx,edgesX,tx⟩ := hx
    obtain ⟨sy,edgesY,ty⟩ := hy
    refine absent ⟨z.1,z.2,k,sx,sy,edgesX,edgesY,fun i ↦ ⟨both.1 i,both.2.1 i⟩,?_,?_⟩
    · intro S
      obtain ⟨j,hj⟩ := tx S
      obtain ⟨l,hl⟩ := ty S
      exact ⟨max j l,fun t ht ↦ ⟨hj t ((le_max_left _ _).trans_lt ht),hl t ((le_max_right _ _).trans_lt ht)⟩⟩
    · intro s t late eq
      exact late.elim (not_lt_of_ge (both.2.2 s t eq).1) (not_lt_of_ge (both.2.2 s t eq).2)
  exact positive.ne' (by simpa only [ae_iff,not_not] using outside)

end Walk

end Erdos64.ExpanderDegreeMoments
