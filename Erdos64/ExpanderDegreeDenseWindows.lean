import Erdos64.ExpanderDegreePortDensity

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles MeasureTheory Filter Topology Finset
open scoped Classical ENNReal

/-- From the graph-sequence assumptions, one fixed increment set and one
uniform stationary-mass lower bound work at every fixed walk horizon. -/
theorem exists_degree_dense_half_windows {α A η h : ℝ} {m : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (δ : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ 0 < δ ∧ ∀ j, ∀ᶠ i in atTop,
        δ ≤ ∑ w ∈ univ.filter (fun w ↦ ∀ s ∈ S, 0 < s ∧ HalfWindowIncrement (H (f i)) w B s j),
          degreeMass (H (f i)) w := by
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
  have arcsAE : ∀ᵐ x ∂L.profileMeasure, ShortCycleCode m (x m) →
      ∃ V G o, RealizesDegreeProfile x V G o ∧
        ∃ inst : ∀ v, Fintype (G.neighborSet v), letI := inst
          HasHalfEscapeArcs G := by
    filter_upwards [structureAE,meetingsAE] with x hx summable short
    obtain ⟨U,G,o,graph,_,shore,deg,root,loc⟩ := hx
    letI (v : U) : Finite (G.neighborSet v) := graph.2.1 v
    letI neighbors (v : U) : Fintype (G.neighborSet v) := Fintype.ofFinite _
    letI : Countable U := countable_of_connected_locally_finite G o graph.1
    have minimum (v : U) : 3 ≤ G.degree v := by
      simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using deg v
    letI pos : Fact (∀ v, 0 < G.degree v) := ⟨fun v ↦ by have := minimum v; omega⟩
    letI : MeasurableSpace U := ⊤
    letI : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
    have rate := degreeRate_bounds hp
    have small : Real.sqrt (degreeRate h) < 1 := by
      nlinarith [Real.sq_sqrt rate.1.le, Real.sqrt_nonneg (degreeRate h)]
    have heat := fun t v w ↦ local_half_heat_bound G (fun i ↦ H (k i)) root loc graph.1
      growth (fun i ↦ mind (k i)) hp (fun i ↦ expand (k i)) t v w (pos.out v)
    obtain ⟨u,c,cycle,_,_⟩ := (graph.shortCycleCode_iff m).mp short
    exact ⟨U,G,o,graph,neighbors,hasHalfEscapeArcs G graph.1 shore minimum ⟨u,c,cycle⟩
      (halfPath_transient_trace G (Real.sqrt_nonneg _) small heat)
      (graph.finite_pair_meeting_times G summable)
      (fun S u many ↦ halfPath_positive_escape G S u (Real.sqrt_nonneg _) small heat many)⟩
  obtain ⟨S,B,ne,gcd,good⟩ := exists_positive_halfPortCylinder L positive arcsAE
  obtain ⟨δ,hδ,paths⟩ := halfPortCylinder_finite_density (fun i ↦ H (k i)) L lim
    (fun i ↦ mind (k i)) good
  exact ⟨k,S,B,δ,hk,ne,gcd,hδ,paths⟩

theorem exists_degree_dense_bounded_neighborhood_windows {α A η h : ℝ} {m : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B D : ℕ) (δ : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ 0 < δ ∧ ∀ j, ∀ᶠ i in atTop,
        δ ≤ ∑ w ∈ univ.filter (fun w ↦
          (∀ v, (H (f i)).edist w v ≤ ((3*B : ℕ) : ENat) → (H (f i)).degree v ≤ D) ∧
          ∀ s ∈ S, 0 < s ∧ HalfWindowIncrement (H (f i)) w B s j),
          degreeMass (H (f i)) w := by
  classical
  obtain ⟨f,S,B,δ,hf,ne,gcd,hδ,lower⟩ :=
    exists_degree_dense_half_windows ha hl he hp H mind mom dense orders conn deleted expand
  obtain ⟨D,tail⟩ := uniform_ball_degree_tail (A := A) ha (3*B) (δ/2) (half_pos hδ)
  refine ⟨f,S,B,D,δ/2,hf,ne,gcd,half_pos hδ,fun j ↦ ?_⟩
  filter_upwards [lower j] with i hi
  let G := H (f i)
  let good (w : Fin (n (f i))) := ∀ v, G.edist w v ≤ ((3*B : ℕ) : ENat) → G.degree v ≤ D
  let port (w : Fin (n (f i))) := ∀ s ∈ S, 0 < s ∧ HalfWindowIncrement G w B s j
  let T := univ.filter fun w ↦ good w ∧ port w
  have low : mass G (badBall G (3*B) D) ≤ δ/2 := tail _ G (mind (f i)) (mom (f i))
  have vp : 0 < volume G := sum_pos (fun w _ ↦ by exact_mod_cast
    ((Nat.zero_lt_succ 2).trans_le (mind (f i) w))) univ_nonempty
  have nonneg w : 0 ≤ degreeMass G w := div_nonneg (Nat.cast_nonneg _) vp.le
  have bad (w) (hh : ¬ good w) : w ∈ badBall G (3*B) D := by
    unfold good at hh
    push_neg at hh
    obtain ⟨v,near,degree⟩ := hh
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.coe_ne_top _) near)
    rw [← hp] at near
    simp only [badBall,mem_filter,mem_univ,true_and]
    exact ⟨v,p,by exact_mod_cast near,degree⟩
  have badSum : (∑ w, if w ∈ badBall G (3*B) D then degreeMass G w else 0) =
      mass G (badBall G (3*B) D) := by
    rw [← sum_filter]
    unfold mass
    congr 1
    ext w
    simp
  have compare : (∑ w ∈ univ.filter port, degreeMass G w) ≤
      (∑ w ∈ T, degreeMass G w) + mass G (badBall G (3*B) D) := by
    rw [← badSum,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro w _
    change (if port w then degreeMass G w else 0) ≤
      (if good w ∧ port w then degreeMass G w else 0) +
      (if w ∈ badBall G (3*B) D then degreeMass G w else 0)
    by_cases hp : port w
    · by_cases hg : good w
      · simp [hp,hg,nonneg w,apply_ite]
      · simp [hp,hg,bad w hg]
    · by_cases hb : w ∈ badBall G (3*B) D <;> simp [hp,hb,nonneg w]
  change δ / 2 ≤ ∑ w ∈ T, degreeMass G w
  change δ ≤ ∑ w ∈ univ.filter port, degreeMass G w at hi
  linarith

end Erdos64.ExpanderDegreeMoments

