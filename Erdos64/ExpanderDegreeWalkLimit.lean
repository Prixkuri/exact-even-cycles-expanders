import Erdos64.ExpanderDegreeTransience

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph Finset ExpanderExactCycles MeasureTheory Filter Topology
open scoped Classical ENNReal

/-- One short-cycle realization retains the structural, escape, and pair
intersection properties on the same subsequence. -/
theorem exists_degree_limit_with_walk_properties {α A η h : ℝ} {m : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (k : ℕ → ℕ) (L : DegreeBallLaw), StrictMono k ∧
      (∀ r a, Tendsto (fun i ↦ ballMass (H (k i)) r a) atTop (𝓝 (L.prob r a))) ∧
      ∃ x U G o, RealizesDegreeProfile x U G o ∧ Infinite U ∧ NoFiniteShore G 1 ∧
        RootOnShortCycle G o m ∧
        (∃ root, RootedLocallyConverges G o (fun i ↦ H (k i)) root) ∧
        ∃ neighbors : ∀ v, Fintype (G.neighborSet v), letI := neighbors
        ∃ _ : Countable U,
        ∃ _ : Fact (∀ v, 0 < G.degree v),
        letI : MeasurableSpace U := ⊤
        letI : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
        (∀ v, 3 ≤ G.degree v) ∧
        (∀ u, ∀ᵐ z ∂halfPathMeasure G u, z 0 = u ∧
          (∀ i, z i = z (i+1) ∨ G.Adj (z i) (z (i+1))) ∧
          ∀ S : Finset U, ∃ k : ℕ, ∀ t > k, z t ∉ S) ∧
        (∀ (S : Finset U) u,
          Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
          0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) ∧
        ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v),
          Set.Finite {p : ℕ × ℕ | z.1 p.1 = z.2 p.2} := by
  classical
  obtain ⟨k,L,hk,lim,structureAE⟩ := exists_degree_structural_limit ha H mind mom orders conn deleted
  have growth := orders.comp hk.tendsto_atTop
  have mass := degree_limit_short_cycle_mass ha he.le (fun i ↦ H (k i)) (fun i ↦ mind (k i))
    (fun i ↦ mom (k i)) (fun i ↦ dense (k i)) L (lim m)
  have vp : 0 < volume (H 0) := sum_pos (fun v _ ↦ by exact_mod_cast
    (show 0 < (H 0).degree v by have := mind 0 v; omega)) univ_nonempty
  have vu := volume_upper (H 0) ha.le (mind 0) (by simpa using mom 0)
  have ap : 0 < A := pos_of_mul_pos_left (vp.trans_le vu) (by positivity)
  have positive : 0 < L.profileMeasure {x | ShortCycleCode m (x m)} :=
    (ENNReal.ofReal_pos.mpr (by positivity)).trans_le mass
  have meetingsAE := ae_summable_meetings (fun i ↦ H (k i)) ha hl hp (fun i ↦ mind (k i))
    (fun i ↦ mom (k i)) growth (fun i ↦ expand (k i)) L lim
  have combined := structureAE.and meetingsAE
  obtain ⟨x, short, ⟨U,G,o,graph,inf,shore,deg,root,loc⟩, summable⟩ :
      ∃ x : ℕ → FiniteRootType, ShortCycleCode m (x m) ∧ _ := by
    by_contra absentAll
    have absent : ∀ᵐ x ∂L.profileMeasure, ¬ ShortCycleCode m (x m) :=
      combined.mono (fun x hx short ↦ absentAll ⟨x,short,hx⟩)
    exact positive.ne' (by simpa only [ae_iff,not_not] using absent)
  letI (v : U) : Finite (G.neighborSet v) := graph.2.1 v
  letI neighbors (v : U) : Fintype (G.neighborSet v) := Fintype.ofFinite _
  letI countable : Countable U := countable_of_connected_locally_finite G o graph.1
  have minDegree (v : U) : 3 ≤ G.degree v := by
    simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using deg v
  letI pos : Fact (∀ v, 0 < G.degree v) := ⟨fun v ↦ by have := minDegree v; omega⟩
  letI : MeasurableSpace U := ⊤
  letI : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have rate := degreeRate_bounds hp
  have small : Real.sqrt (degreeRate h) < 1 := by
    nlinarith [Real.sq_sqrt rate.1.le, Real.sqrt_nonneg (degreeRate h)]
  have heat := fun t v w ↦ local_half_heat_bound G (fun i ↦ H (k i)) root loc graph.1
    growth (fun i ↦ mind (k i)) hp (fun i ↦ expand (k i)) t v w (pos.out v)
  refine ⟨k,L,hk,lim,x,U,G,o,graph,inf,shore,(graph.shortCycleCode_iff m).mp short,
    ⟨root,loc⟩,neighbors,countable,pos,minDegree,
    halfPath_transient_trace G (Real.sqrt_nonneg _) small heat,?_,?_⟩
  · intro S u many
    exact halfPath_positive_escape G S u (Real.sqrt_nonneg _) small heat many
  · exact graph.finite_pair_meeting_times G summable

end Erdos64.ExpanderDegreeMoments
