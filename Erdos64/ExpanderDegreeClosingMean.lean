import Erdos64.ExpanderDegreeFullCounts
import Erdos64.ExpanderClosingScales
import Erdos64.ExpanderClosingSamples

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private walkMean_scale walkMean_sum from Erdos64.ExpanderWalkWindows

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def weightedClosingMean (π : V → ℝ) (K : Matrix V V ℝ) (m T L N : ℕ)
    (F : ClosingSample V → ℝ) : ℝ :=
  ∑ a, π a * ∑ b, π b * ∑ c, π c * closingMean K m T L N a b c F

theorem exists_valid_of_weightedClosingMean_lt (π : V → ℝ) (K : Matrix V V ℝ)
    (nnπ : ∀ u,0 ≤ π u) (mass : ∑ u,π u = 1) (nnK : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v)
    (bad : ClosingSample V → Prop)
    (small : weightedClosingMean π K m T L N (fun s ↦ eventIndicator (bad s)) < 1) :
    ∃ a b c s,s.Valid K m T L N a b c ∧ ¬bad s := by
  by_contra! h
  have lower (a b c : V) : 1 ≤ closingMean K m T L N a b c (fun s ↦ eventIndicator (bad s)) := by
    by_contra! low
    obtain ⟨s,valid,good⟩ := exists_valid_of_closingMean_lt K nnK row a b c pos bad low
    exact good (h a b c s valid)
  have avg {F : V → ℝ} (bound : ∀ u,1 ≤ F u) : 1 ≤ ∑ u,π u * F u := by
    rw [← mass]
    exact sum_le_sum (fun u _ ↦ le_mul_of_one_le_right (nnπ u) (bound u))
  exact small.not_ge (avg fun a ↦ avg fun b ↦ avg fun c ↦ lower a b c)

omit [DecidableEq V] in
private theorem weighted_walk_comm (π : V → ℝ) (K : Matrix V V ℝ)
    (N : ℕ) (u : V) (F : V → List V → ℝ) :
    (∑ v, π v * walkMean K N u (F v)) =
      walkMean K N u (fun xs ↦ ∑ v,π v * F v xs) := by
  simp only [walkMean_scale,walkMean_sum]

/-- The stationary law of the three free trajectories is a product even in
the closing experiment, where the bridge endpoints depend on stopping times. -/
theorem weightedClosingMean_walks (π : V → ℝ) (K : Matrix V V ℝ)
    (row : ∀ u,∑ v,K u v = 1) {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v)
    (F : List V → List V → List V → ℝ) :
    weightedClosingMean π K m T L N (fun s ↦ F s.first s.second s.third) =
      weightedTraceMean π K N (fun xs ↦ weightedTraceMean π K N
        (fun ys ↦ weightedTraceMean π K N (F xs ys))) := by
  simp only [weightedClosingMean,closingMean_walks K row _ _ _ pos,threeWalkMean]
  simp_rw [weighted_walk_comm]
  rfl

variable [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Once the scalar exponential is small relative to total degree, the
finite walk has a pointwise relative approximation to its stationary law. -/
theorem degree_relative_mixing {h : ℝ} (hp : 0 < h) (mind : ∀ u,3 ≤ G.degree u)
    (expand : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard) (t : ℕ)
    (small : volume G * (Real.sqrt (degreeRate h))^t ≤ 1/3) (u v : V) :
    |(halfLazy G ^ t) u v - degreeMass G v| ≤ degreeMass G v/3 := by
  have pos (x : V) : 0 < G.degree x := (Nat.zero_lt_succ 2).trans_le (mind x)
  have one (x : V) : 1 ≤ (G.degree x : ℝ) := by exact_mod_cast (show 1 ≤ G.degree x by have := mind x; omega)
  have ν : 0 < volume G := sum_pos (fun u _ ↦ by exact_mod_cast pos u) univ_nonempty
  let ρ := Real.sqrt (degreeRate h)
  let d := (halfLazy G ^ t) u v - degreeMass G v
  have contraction := degree_pointwise_sq G hp pos expand u v t
  have square : (ρ^t)^2 = degreeRate h ^ t := by
    rw [← pow_mul,pow_mul',Real.sq_sqrt (degreeRate_bounds hp).1.le]
  have cmp : d^2 ≤ ((G.degree v : ℝ)*ρ^t)^2 := by
    have s := (le_mul_of_one_le_left (sq_nonneg d) (one u)).trans contraction
    rw [mul_pow,square]
    exact s.trans (by
      rw [mul_comm ((G.degree v : ℝ)^2)]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [one v] : (G.degree v : ℝ) ≤ (G.degree v : ℝ)^2)
        (pow_nonneg (degreeRate_bounds hp).1.le _))
  have lo := sq_le_sq.mp cmp
  have rightNonneg : 0 ≤ (G.degree v : ℝ)*ρ^t :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
  rw [abs_of_nonneg rightNonneg] at lo
  refine lo.trans ?_
  have rhs : ρ^t ≤ 1/3 / volume G := (le_div_iff₀ ν).mpr (by simpa [mul_comm,ρ] using small)
  exact (mul_le_mul_of_nonneg_left rhs (Nat.cast_nonneg _)).trans_eq (by unfold degreeMass; ring)

theorem degree_mixes_at_closing_time {α A h : ℝ} (ha : 0 ≤ α) (hp : 0 < h)
    (mind : ∀ u, 3 ≤ G.degree u)
    (moment : (∑ v, (G.degree v : ℝ)^(1+α)) ≤ A*Fintype.card V)
    (large : A ≤ Fintype.card V)
    (expand : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (t : ℕ) (late : closingMixTime (Real.sqrt (Real.sqrt (degreeRate h))) (Fintype.card V) ≤ t)
    (u v : V) :
    |(halfLazy G ^ t) u v - degreeMass G v| ≤ degreeMass G v/3 := by
  let ρ := Real.sqrt (degreeRate h)
  let σ := Real.sqrt ρ
  let n := Fintype.card V
  have rate := degreeRate_bounds hp
  have rp : 0 < ρ := Real.sqrt_pos.mpr rate.1
  have rl : ρ < 1 := by
    dsimp [ρ]
    nlinarith [Real.sq_sqrt rate.1.le, Real.sqrt_nonneg (degreeRate h)]
  have sl : σ < 1 := by
    dsimp only [σ]
    nlinarith [Real.sq_sqrt rp.le, Real.sqrt_nonneg ρ]
  have diagonal := closingMixTime_mixes (Real.sqrt_pos.mpr rp) sl (Fintype.card_pos (α := V))
  have approx : (n : ℝ)*σ^t ≤ 1/3 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (Real.sqrt_nonneg _) sl.le late) (Nat.cast_nonneg _)).trans diagonal
  have volumeBound : volume G ≤ (n : ℝ)^2 := (volume_upper G ha mind moment).trans
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_right large (Nat.cast_nonneg _))
  have identity : (n : ℝ)^2*ρ^t = ((n : ℝ)*σ^t)^2 := by
    rw [mul_pow,← pow_mul,pow_mul',Real.sq_sqrt rp.le]
  apply degree_relative_mixing G hp mind expand t _ u v
  calc
    _ ≤ (n : ℝ)^2*ρ^t := mul_le_mul_of_nonneg_right volumeBound (pow_nonneg rp.le _)
    _ = ((n : ℝ)*σ^t)^2 := identity
    _ ≤ (1/3 : ℝ)^2 := pow_le_pow_left₀ (by dsimp [σ]; positivity) approx 2
    _ ≤ 1/3 := by norm_num

omit [Nonempty V] in
theorem half_trace_chain {n : ℕ} {u : V} {xs : List V}
    (valid : TraceFrom (halfLazy G) n u xs) : xs.IsChain (fun x y ↦ x = y ∨ G.Adj x y) := by
  have h := valid.2.2
  clear valid
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b bs =>
      change 0 < halfLazy G a b * walkWeight (halfLazy G) (b::bs) at h
      have tail := pos_of_mul_pos_right h (halfLazy_nonneg G a b)
      have edge : a = b ∨ G.Adj a b := by
        by_contra! forbidden
        simp [halfLazy,forbidden.1,forbidden.2] at h
      exact (ih tail).cons' (by simpa using edge)

end Erdos64.ExpanderDegreeMoments
