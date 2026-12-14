import Erdos64.ExpanderDegreeClosingMean

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private ballFinset mem_ballFinset from Erdos64.ExpanderRootedBallLaws
open private indicator_nn from Erdos64.ExpanderDegreeRetention

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local clearance is required only around vertices with controlled balls.
Equality remains forbidden even when neither vertex has a controlled ball. -/
def DegreeCollision (r D : ℕ) (u v : V) : Prop :=
  u = v ∨ (GoodBall G u r D ∧ G.edist u v ≤ (r : ENat)) ∨
    (GoodBall G v r D ∧ G.edist v u ≤ (r : ENat))

omit [DecidableEq V] [Nonempty V] in
theorem degreeCollision_symm (r D : ℕ) {u v : V} :
    DegreeCollision G r D u v ↔ DegreeCollision G r D v u := by
  unfold DegreeCollision
  rw [eq_comm (a := v) (b := u)]
  tauto

omit [DecidableEq V] in
private theorem positiveVolume (mind : ∀ u,3 ≤ G.degree u) : 0 < volume G :=
  sum_pos (fun u _ ↦ by exact_mod_cast ((Nat.zero_lt_succ 2).trans_le (mind u))) univ_nonempty

theorem degreeCollisionMass_lower (mind : ∀ u,3 ≤ G.degree u) :
    1 / (Fintype.card V : ℝ) ≤ ∑ u, (degreeMass G u)^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ ↦ (1:ℝ)) (degreeMass G)
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  simpa [degreeMass_sum G (positiveVolume G mind),mul_comm] using cs

omit [DecidableEq V] in
theorem degree_good_ball_mass (mind : ∀ u,3 ≤ G.degree u) {r D : ℕ} {x : V}
    (cap : GoodBall G x r D) :
    ∑ y ∈ ballFinset G x r, degreeMass G y ≤
      rootedBallBound D r * ((D : ℝ) / (3 * Fintype.card V)) := by
  have vol := positiveVolume G mind
  have count : (ballFinset G x r).card ≤ rootedBallBound D r :=
    card_ballFinset_le_local G x r (fun y hy ↦ by
      have same : @SimpleGraph.degree V G y
          (@SimpleGraph.neighborSetFintype V G _ (fun a b ↦ Classical.propDecidable (G.Adj a b)) y) =
            G.degree y := by congr; exact Subsingleton.elim _ _
      rw [same]
      exact cap y hy)
  have small (y) (hy : y ∈ ballFinset G x r) : degreeMass G y ≤ (D : ℝ)/(3*Fintype.card V) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cap y (mem_ballFinset.mp hy))) vol.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (volume_lower G mind))
  calc
    _ ≤ ∑ _ ∈ ballFinset G x r, (D : ℝ)/(3*Fintype.card V) := sum_le_sum small
    _ = (ballFinset G x r).card * ((D : ℝ)/(3*Fintype.card V)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)

theorem degree_independent_collision_bound (mind : ∀ u,3 ≤ G.degree u) (r D : ℕ) :
    (∑ u, degreeMass G u * ∑ v, degreeMass G v * eventIndicator (DegreeCollision G r D u v)) ≤
      (1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*(∑ u, (degreeMass G u)^2) := by
  let π := degreeMass G
  let χ := ∑ u, (π u)^2
  let C := rootedBallBound D r * ((D : ℝ)/(3*Fintype.card V))
  let F (u v : V) := eventIndicator (GoodBall G u r D ∧ G.edist u v ≤ (r : ENat))
  have ν := positiveVolume G mind
  have nonneg (u : V) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) ν.le
  have nh (u v : V) : 0 ≤ F u v := indicator_nn _
  have ballast (u : V) : (∑ v, π v * F u v) ≤ C := by
    by_cases good : GoodBall G u r D
    · simp only [F,eventIndicator,good,true_and,mul_ite,mul_one,mul_zero]
      simp_rw [← mem_ballFinset (G := G) (o := u) (r := r)]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      exact degree_good_ball_mass G mind good
    · simp only [F,eventIndicator,good,false_and,if_false,mul_zero,sum_const_zero]
      dsimp [C]
      positivity
  have balls : (∑ u, π u * ∑ v, π v * F u v) ≤ C := by
    refine (sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (ballast u) (nonneg u)).trans_eq ?_
    rw [← sum_mul,show ∑ u, π u = 1 from degreeMass_sum G ν,one_mul]
  have dup (u v : V) :
      eventIndicator (DegreeCollision G r D u v) ≤
        eventIndicator (u = v) + F u v + F v u := by
    by_cases hit : DegreeCollision G r D u v
    · rw [show eventIndicator (DegreeCollision G r D u v) = 1 from if_pos hit]
      have non := indicator_nn (u = v)
      rcases hit with a | b | c
      · rw [show eventIndicator (u = v) = 1 from if_pos a]
        linarith [nh u v,nh v u]
      · rw [show F u v = 1 from if_pos b]
        linarith [nh v u]
      · rw [show F v u = 1 from if_pos c]
        linarith [nh u v]
    · rw [show eventIndicator (DegreeCollision G r D u v) = 0 from if_neg hit]
      exact add_nonneg (add_nonneg (indicator_nn _) (nh u v)) (nh v u)
  have diagonal (u : V) : (∑ v, π v * eventIndicator (u = v)) = π u := by
    simp [eventIndicator,mul_ite]
  have swap : (∑ u, π u * ∑ v, π v * F v u) = ∑ u, π u * ∑ v, π v * F u v := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  calc
    _ ≤ ∑ u, π u * ∑ v, π v * (eventIndicator (u = v) + F u v + F v u) :=
      sum_le_sum (fun u _ ↦ mul_le_mul_of_nonneg_left
        (sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (dup u v) (nonneg v)) (nonneg u))
    _ = χ + (∑ u, π u * ∑ v, π v * F u v) + (∑ u, π u * ∑ v, π v * F u v) := by
      simp only [mul_add,sum_add_distrib,diagonal,swap,χ,pow_two]
    _ ≤ χ + C + C := add_le_add (add_le_add_left balls _) balls
    _ ≤ _ := by
      have scale := mul_le_mul_of_nonneg_left (degreeCollisionMass_lower G mind)
        (show 0 ≤ (rootedBallBound D r : ℝ)*(D:ℝ)/3 by positivity)
      have id : C = (rootedBallBound D r : ℝ)*(D:ℝ)/3 * (1/Fintype.card V) := by
        dsimp [C]
        ring
      rw [id]
      change _ ≤ (1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*χ
      linarith only [scale]

omit [Nonempty V] in
theorem weightedTraceMean_vertex_score (π : V → ℝ) (K : Matrix V V ℝ)
    (bal : Balanced π K) (row : ∀ u, ∑ v, K u v = 1)
    {i N : ℕ} (inside : i ≤ N) (F : V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ (zs[i]?).elim 0 F) = ∑ u, π u * F u := by
  have eq := weighted_window bal row (j := i) (w := 0) (N := N)
    (by simpa only [Nat.add_zero] using inside) (fun zs ↦ zs.head?.elim 0 F)
  simpa only [traceWindow,List.head?_take,Nat.zero_add,Nat.one_ne_zero,if_false,List.head?_eq_getElem?,
    List.getElem?_take_of_lt (Nat.zero_lt_succ 0),List.getElem?_drop,Nat.add_zero,
    weightedTraceMean,walkMean,List.getElem?_cons_zero,Option.elim_some]
    using eq

theorem degree_cross_position_bound (mind : ∀ u,3 ≤ G.degree u)
    {i j N M : ℕ} (hi : i ≤ N) (hj : j ≤ M) (r D : ℕ) :
    let π := degreeMass G
    let K := halfLazy G
    weightedTraceMean π K N (fun xs ↦ weightedTraceMean π K M (fun ys ↦
      (xs[i]?).elim 0 fun u ↦ (ys[j]?).elim 0 fun v ↦ eventIndicator (DegreeCollision G r D u v))) ≤
        (1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*(∑ u, (π u)^2) := by
  dsimp only
  let π := degreeMass G
  let K := halfLazy G
  have pos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have bal := halfLazy_balanced G pos
  have row := fun u ↦ halfLazy_row G u (pos u)
  have inner (xs : List V) : weightedTraceMean π K M (fun ys ↦
      (xs[i]?).elim 0 fun u ↦ (ys[j]?).elim 0 fun v ↦ eventIndicator (DegreeCollision G r D u v)) =
        (xs[i]?).elim 0 (fun u ↦ ∑ v, π v * eventIndicator (DegreeCollision G r D u v)) := by
    cases eq : xs[i]? with
    | none => exact weightedTraceMean_const (degreeMass_sum G (positiveVolume G mind)) row M 0
    | some u => exact weightedTraceMean_vertex_score π K bal row hj _
  exact (congrArg (weightedTraceMean π K N) (funext inner)).le.trans
    ((weightedTraceMean_vertex_score π K bal row hi _).le.trans
      (degree_independent_collision_bound G mind r D))

theorem degree_lag_position_bound (mind : ∀ u,3 ≤ G.degree u)
    {i j N : ℕ} (order : i ≤ j) (inside : j ≤ N) (r D : ℕ)
    (mix : ∀ u v, (halfLazy G ^ (j-i)) u v ≤ (4/3)*degreeMass G v) :
    let π := degreeMass G
    let K := halfLazy G
    weightedTraceMean π K N (fun xs ↦ (xs[i]?).elim 0 fun u ↦ (xs[j]?).elim 0
      fun v ↦ eventIndicator (DegreeCollision G r D u v)) ≤
        (4/3)*((1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*(∑ u, (π u)^2)) := by
  dsimp only
  have pos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  rw [weighted_lag_score (halfLazy_balanced G pos) (fun u ↦ halfLazy_row G u (pos u)) order inside]
  have cmp :
      (∑ u, degreeMass G u * ∑ v, (halfLazy G ^ (j-i)) u v *
        eventIndicator (DegreeCollision G r D u v)) ≤
      ∑ u, degreeMass G u * ∑ v, ((4/3)*degreeMass G v) *
        eventIndicator (DegreeCollision G r D u v) := by
    exact sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (mix u v) (indicator_nn _))
      (div_nonneg (Nat.cast_nonneg _) (positiveVolume G mind).le)
  refine cmp.trans ?_
  simp only [mul_assoc,← mul_sum,mul_left_comm (degreeMass G _) (4/3 : ℝ)]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (degree_independent_collision_bound G mind r D)
      (by norm_num : 0 ≤ (4/3 : ℝ))

def degreeTraceCollisionAt (r D i j : ℕ) (xs ys : List V) : Prop :=
  ∃ u v, xs[i]? = some u ∧ ys[j]? = some v ∧ DegreeCollision G r D u v

omit [DecidableEq V] [Nonempty V] in
private theorem degreeTraceCollisionAt_indicator (r D i j : ℕ) (xs ys : List V) :
    eventIndicator (degreeTraceCollisionAt G r D i j xs ys) =
      (xs[i]?).elim 0 fun u ↦ (ys[j]?).elim 0 fun v ↦ eventIndicator (DegreeCollision G r D u v) := by
  cases x : xs[i]? <;> cases y : ys[j]? <;> simp [degreeTraceCollisionAt,eventIndicator,x,y]

theorem degree_cross_trace_bound (mind : ∀ u,3 ≤ G.degree u) (r D N M : ℕ) :
    let π := degreeMass G
    let K := halfLazy G
    weightedTraceMean π K N (fun xs ↦ weightedTraceMean π K M (fun ys ↦ eventIndicator
      (∃ i ∈ range (N+1), ∃ j ∈ range (M+1), degreeTraceCollisionAt G r D i j xs ys))) ≤
      (N+1)*(M+1)*((1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*(∑ u, (π u)^2)) := by
  dsimp only
  let π := degreeMass G
  let K := halfLazy G
  let e := (1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*(∑ u,(π u)^2)
  have nnπ (u : V) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) (positiveVolume G mind).le
  have nnK := halfLazy_nonneg G
  have le (xs : List V) :
      weightedTraceMean π K M (fun ys ↦ eventIndicator
        (∃ i ∈ range (N+1), ∃ j ∈ range (M+1), degreeTraceCollisionAt G r D i j xs ys)) ≤
        ∑ i ∈ range (N+1), ∑ j ∈ range (M+1), weightedTraceMean π K M (fun ys ↦
          eventIndicator (degreeTraceCollisionAt G r D i j xs ys)) := by
    exact (weighted_union_bound π K nnπ nnK M _ _).trans (sum_le_sum fun i _ ↦
      weighted_union_bound π K nnπ nnK M _ _)
  apply (weightedTraceMean_mono nnπ nnK N le).trans
  simp_rw [weightedTraceMean_sum]
  calc
    _ ≤ ∑ _ ∈ range (N+1), ∑ _ ∈ range (M+1), e := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      simp_rw [degreeTraceCollisionAt_indicator]
      exact degree_cross_position_bound G mind (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hj)) r D
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,e,π]
      ring

theorem degree_far_trace_bound (mind : ∀ u,3 ≤ G.degree u) (r D L N : ℕ)
    (mix : ∀ t ≥ L,∀ u v, (halfLazy G ^ t) u v ≤ (4/3)*degreeMass G v) :
    let π := degreeMass G
    let K := halfLazy G
    weightedTraceMean π K N (fun xs ↦ eventIndicator
      (∃ i ∈ range (N+1), ∃ j ∈ range (N+1), i+L < j ∧ degreeTraceCollisionAt G r D i j xs xs)) ≤
      (N+1)^2*((4/3)*((1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*(∑ u,(π u)^2))) := by
  dsimp only
  let π := degreeMass G
  let K := halfLazy G
  let e := (4/3)*((1 + 2*(rootedBallBound D r : ℝ)*(D:ℝ)/3)*(∑ u,(π u)^2))
  have nnπ (u : V) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) (positiveVolume G mind).le
  have nnK := halfLazy_nonneg G
  have pos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  apply (weighted_union_bound π K nnπ nnK N _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (N+1), ∑ _ ∈ range (N+1), e := by
      apply sum_le_sum
      intro i hi
      apply (weighted_union_bound π K nnπ nnK N _ _).trans
      apply sum_le_sum
      intro j hj
      by_cases gap : i+L < j
      · simp only [gap,true_and,degreeTraceCollisionAt_indicator]
        exact degree_lag_position_bound G mind (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))
          r D (mix (j-i) (by omega))
      · change weightedTraceMean π K N (fun xs ↦ eventIndicator
          (i+L < j ∧ degreeTraceCollisionAt G r D i j xs xs)) ≤ e
        simp only [gap,false_and,eventIndicator,if_false]
        rw [weightedTraceMean_const (degreeMass_sum G (positiveVolume G mind))
          (fun u ↦ halfLazy_row G u (pos u))]
        dsimp [e]
        positivity
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,e,π]
      ring

end Erdos64.ExpanderDegreeMoments
