import Erdos64.ExpanderDegreeCovariance

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private ballFinset mem_ballFinset from Erdos64.ExpanderRootedBallLaws

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  {h : ℝ} (hp : 0 < h) (mind : ∀ u, 3 ≤ G.degree u)
  (expand : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
    h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)

omit [DecidableEq V] [Nonempty V] in
include mind in
private theorem degree_positive (u : V) : 0 < G.degree u :=
  (Nat.zero_lt_succ 2).trans_le (mind u)

omit [DecidableEq V] in
include mind in
private theorem volume_positive : 0 < volume G :=
  sum_pos (fun u _ ↦ by exact_mod_cast degree_positive G mind u) univ_nonempty

include hp mind expand in
theorem bounded_destination_heat {u v : V} {D : ℕ} (cap : G.degree v ≤ D) (t : ℕ) :
    (halfLazy G ^ t) u v ≤ degreeMass G v +
      Real.sqrt D * (Real.sqrt (degreeRate h)) ^ t := by
  have a : 1 ≤ (G.degree u : ℝ) := by
    exact_mod_cast (show 1 ≤ G.degree u by have := mind u; omega)
  have b : (G.degree v : ℝ) ≤ D := by exact_mod_cast cap
  have q := degree_pointwise_sq G hp (degree_positive G mind) expand u v t
  have le : ((halfLazy G ^ t) u v - degreeMass G v)^2 ≤ (D : ℝ) * degreeRate h ^ t := by
    rw [mul_comm (degreeRate h ^ t)] at q
    exact ((le_mul_of_one_le_left (sq_nonneg _) a).trans q).trans
      (mul_le_mul_of_nonneg_right b (pow_nonneg (degreeRate_bounds hp).1.le _))
  have eq : (Real.sqrt D * (Real.sqrt (degreeRate h))^t)^2 = (D : ℝ) * degreeRate h ^ t := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,pow_mul',Real.sq_sqrt (degreeRate_bounds hp).1.le]
  rw [← eq] at le
  have bound := (abs_le.mp ((sq_le_sq.mp le).trans_eq (abs_of_nonneg (by positivity)))).2
  linarith

include hp mind expand in
theorem bounded_ball_heat {x : V} (r D t : ℕ)
    (cap : ∀ y, G.edist x y ≤ (r : ENat) → G.degree y ≤ D) :
    (∑ y ∈ ballFinset G x r, (halfLazy G ^ t) x y) ≤
      rootedBallBound D r * ((D : ℝ) / (3 * Fintype.card V) +
        Real.sqrt D * (Real.sqrt (degreeRate h)) ^ t) := by
  let c := (D : ℝ) / (3 * Fintype.card V) + Real.sqrt D * (Real.sqrt (degreeRate h)) ^ t
  have count := card_ballFinset_le_local G x r (D := D) (fun y hy ↦ by
    have same : @SimpleGraph.degree V G y
        (@SimpleGraph.neighborSetFintype V G _ (fun a b ↦ Classical.propDecidable (G.Adj a b)) y) =
          G.degree y := by congr; exact Subsingleton.elim _ _
    rw [same]
    exact cap y hy)
  have point (y) (hy : y ∈ ballFinset G x r) : (halfLazy G ^ t) x y ≤ c := by
    have small := cap y (mem_ballFinset.mp hy)
    apply (bounded_destination_heat G hp mind expand small t).trans
    apply add_le_add_right
    have small' : (G.degree y : ℝ) ≤ D := Nat.cast_le.mpr small
    apply (div_le_div_of_nonneg_right small' (volume_positive G mind).le).trans
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (volume_lower G mind)
  calc
    _ ≤ ∑ _ ∈ ballFinset G x r, c := sum_le_sum point
    _ = (ballFinset G x r).card * c := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count)
      (by dsimp [c]; positivity)

include hp mind expand in
theorem weighted_heat_repeated_vertex {i j N : ℕ} (order : i ≤ j) (inside : j ≤ N) :
    weightedTraceMean (degreeMass G) (halfLazy G) N
      (fun zs ↦ (zs[i]?).elim 0 fun x ↦ (zs[j]?).elim 0
        (fun y ↦ eventIndicator (x = y))) ≤
      (∑ z, (degreeMass G z)^2) + (Real.sqrt (degreeRate h))^(j-i) := by
  rw [weighted_lag_score (halfLazy_balanced G (degree_positive G mind))
    (fun u ↦ halfLazy_row G u (degree_positive G mind u)) order inside]
  simpa [eventIndicator,Matrix.one_apply,mul_ite] using
    conductance_meeting_bound G hp (degree_positive G mind) expand 0 (j-i)

def GoodBall (x : V) (r D : ℕ) : Prop :=
  ∀ y, G.edist x y ≤ (r : ENat) → G.degree y ≤ D

include hp mind expand in
private theorem heat_good_ball_score (r D t : ℕ) :
    (∑ x, degreeMass G x * ∑ y, (halfLazy G ^ t) x y *
      eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat))) ≤
      rootedBallBound D r * ((D : ℝ) / (3 * Fintype.card V) +
        Real.sqrt D * (Real.sqrt (degreeRate h)) ^ t) := by
  let C := rootedBallBound D r * ((D : ℝ) / (3 * Fintype.card V) +
      Real.sqrt D * (Real.sqrt (degreeRate h)) ^ t)
  have bound (x : V) : (∑ y, (halfLazy G ^ t) x y *
      eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat))) ≤ C := by
    by_cases good : GoodBall G x r D
    · simp only [eventIndicator,good,true_and,mul_ite,mul_one,mul_zero]
      simp_rw [← mem_ballFinset (G := G) (o := x) (r := r)]
      rw [← sum_filter]
      rw [filter_mem_eq_inter,univ_inter]
      exact bounded_ball_heat G hp mind expand r D t good
    · simp only [eventIndicator,good,false_and,if_false,mul_zero,sum_const_zero]
      dsimp [C]
      positivity
  calc
    _ ≤ ∑ x, degreeMass G x * C := sum_le_sum (fun x _ ↦
      mul_le_mul_of_nonneg_left (bound x) (div_nonneg (Nat.cast_nonneg _) (volume_positive G mind).le))
    _ = C := by rw [← sum_mul,degreeMass_sum G (volume_positive G mind),one_mul]

include hp mind expand in
/-- In the forward direction the root is sampled at the earlier time. -/
theorem weighted_good_ball_return {i j N : ℕ} (order : i ≤ j) (inside : j ≤ N) (r D : ℕ) :
    weightedTraceMean (degreeMass G) (halfLazy G) N
      (fun zs ↦ (zs[i]?).elim 0 fun x ↦ (zs[j]?).elim 0
          (fun y ↦ eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)))) ≤
      rootedBallBound D r * ((D : ℝ) / (3 * Fintype.card V) +
        Real.sqrt D * (Real.sqrt (degreeRate h)) ^ (j-i)) := by
  rw [weighted_lag_score (halfLazy_balanced G (degree_positive G mind))
    (fun u ↦ halfLazy_row G u (degree_positive G mind u)) order inside]
  exact heat_good_ball_score G hp mind expand r D (j-i)

include hp mind expand in
/-- Detailed balance gives the same estimate when the good root is sampled
at the later time in the trajectory. -/
theorem weighted_good_ball_return_backwards {i j N : ℕ} (order : i ≤ j) (inside : j ≤ N) (r D : ℕ) :
    weightedTraceMean (degreeMass G) (halfLazy G) N
      (fun zs ↦ (zs[i]?).elim 0 fun y ↦ (zs[j]?).elim 0
          (fun x ↦ eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)))) ≤
      rootedBallBound D r * ((D : ℝ) / (3 * Fintype.card V) +
        Real.sqrt D * (Real.sqrt (degreeRate h)) ^ (j-i)) := by
  have bal := halfLazy_balanced G (degree_positive G mind)
  rw [weighted_lag_score bal (fun u ↦ halfLazy_row G u (degree_positive G mind u)) order inside]
  have reverse (x y) : degreeMass G x * (halfLazy G ^ (j-i)) x y =
      degreeMass G y * (halfLazy G ^ (j-i)) y x := bal.pow (j-i) x y
  have est := heat_good_ball_score G hp mind expand r D (j-i)
  simp only [mul_sum,← mul_assoc] at est ⊢
  rw [sum_comm]
  exact (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦
    congrArg (fun z : ℝ ↦ z * eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)))
      (reverse y x)).le.trans est

end Erdos64.ExpanderDegreeMoments
