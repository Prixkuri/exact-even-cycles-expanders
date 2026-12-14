import Erdos64.ExpanderThreeStoppedWalks

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)

open private walkMean_mono walkMean_sum walkMean_const from Erdos64.ExpanderWalkWindows
open private ballFinset mem_ballFinset card_ballFinset_le from Erdos64.ExpanderRootedBallLaws

omit [DecidableEq V] in
private theorem walk_union {ι : Type*} (nn : ∀ u v,0 ≤ K u v) (N : ℕ) (u : V)
    (I : Finset ι) (P : ι → List V → Prop) :
    walkMean K N u (fun xs ↦ eventIndicator (∃ i ∈ I,P i xs)) ≤
      ∑ i ∈ I,walkMean K N u (fun xs ↦ eventIndicator (P i xs)) := by
  rw [← walkMean_sum]
  apply walkMean_mono K nn
  intro xs _
  have nonneg i : 0 ≤ eventIndicator (P i xs) := by unfold eventIndicator; split <;> norm_num
  by_cases any : ∃ i ∈ I,P i xs
  · obtain ⟨i,hi,p⟩ := any
    simpa [eventIndicator,show ∃ i ∈ I,P i xs from ⟨i,hi,p⟩,p] using single_le_sum (fun i _ ↦ nonneg i) hi
  · simpa only [eventIndicator,if_neg any] using sum_nonneg (s := I) (fun i _ ↦ nonneg i)

def hitsAt (I : Finset ℕ) (A : Finset V) (xs : List V) : Prop :=
  ∃ j ∈ I,∃ x ∈ A,xs[j]? = some x

theorem walk_hitsAt_le (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    (N : ℕ) (u : V) (I : Finset ℕ) (A : Finset V) (within : ∀ j ∈ I,j ≤ N)
    {d : ℝ} (upper : ∀ j ∈ I,∀ x ∈ A,(K^j) u x ≤ d) :
    walkMean K N u (fun xs ↦ eventIndicator (hitsAt I A xs)) ≤ I.card*A.card*d := by
  apply (walk_union K nn N u I _).trans
  calc
    _ ≤ ∑ j ∈ I,∑ x ∈ A,d := by
      apply sum_le_sum; intro j hj
      apply (walk_union K nn N u A _).trans
      apply sum_le_sum; intro x hx
      rw [walkMean_vertex K row (within j hj)]
      exact upper j hj x hx
    _ = _ := by simp [mul_assoc]

noncomputable def networkNeighborhood (G : SimpleGraph V) (M : ℕ) (U : Finset V) : Finset V :=
  U.biUnion fun u ↦ ballFinset G u M

theorem mem_networkNeighborhood (G : SimpleGraph V) (M : ℕ) (U : Finset V) (x : V) :
    x ∈ networkNeighborhood G M U ↔ ∃ u ∈ U,G.edist u x ≤ (M : ENat) := by
  simp [networkNeighborhood,mem_ballFinset]

theorem card_networkNeighborhood (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (M : ℕ) (U : Finset V) : (networkNeighborhood G M U).card ≤ U.card*rootedBallBound D M := by
  apply (card_biUnion_le ..).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := U) (fun u _ ↦ card_ballFinset_le G cap u M)

/-- Conditional on the initial sites and the initial bridges, the free
walk still has its original law. After time L its one-point marginals
already suffice to test the entire fixed initial network. -/
theorem walk_hits_initialNetwork_le [Nonempty V] (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (M L N : ℕ) (u : V) (U : Finset V) (size : U.card ≤ 4*L+1)
    (mix : ∀ j ≥ L,∀ a x, |(Fintype.card V : ℝ)*(K^j) a x-1| ≤ 1/3) :
    walkMean K N u (fun xs ↦ eventIndicator (hitsAt (Ioc L N) (networkNeighborhood G M U) xs)) ≤
      (N+1 : ℝ)*((4*L+1 : ℕ) : ℝ)*(rootedBallBound D M : ℝ)*(4/(3*(Fintype.card V : ℝ))) := by
  have pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (walk_hitsAt_le K nn row N u _ _ (fun j hj ↦ (mem_Ioc.mp hj).2)
    (d := 4/(3*(Fintype.card V : ℝ))) ?_).trans
  · have count := (card_networkNeighborhood G cap M U).trans (Nat.mul_le_mul_right _ size)
    have time : (Ioc L N).card ≤ N+1 := by rw [Nat.card_Ioc]; omega
    push_cast at *
    calc
      _ ≤ ((N+1 : ℕ) : ℝ)*(((4*L+1)*rootedBallBound D M : ℕ) : ℝ)*(4/(3*(Fintype.card V : ℝ))) := by gcongr
      _ = _ := by push_cast; ring
  · intro j hj x _
    have hi := (abs_le.mp (mix j (mem_Ioc.mp hj).1.le u x)).2
    apply (le_div_iff₀ (by positivity)).2
    linarith

open private stationary_const stationary_right from Erdos64.ExpanderWindowCovariance
open private weight_nonneg from Erdos64.ExpanderWindowCovariance

theorem stationary_hitsAt_le (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) (N : ℕ) (I : Finset ℕ) (A : Finset V)
    (within : ∀ j ∈ I,j ≤ N) :
    stationaryTraceMean K N (fun xs ↦ eventIndicator (hitsAt I A xs)) ≤
      I.card*A.card/(Fintype.card V : ℝ) := by
  apply (stationary_union_bound K nn N I _).trans
  calc
    _ ≤ ∑ _j ∈ I,∑ _x ∈ A,1/(Fintype.card V : ℝ) := by
      apply sum_le_sum; intro j hj
      apply (stationary_union_bound K nn N A _).trans
      apply sum_le_sum; intro x _
      exact (stationary_time_vertex K symm row (within j hj) x).le
    _ = _ := by simp [div_eq_mul_inv,mul_assoc]

/-- Test all pairs of positions on different independent stationary walks,
including time zero and the final positions. -/
theorem distinct_walks_close_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D) (M N : ℕ) :
    stationaryTraceMean K N (fun xs ↦ stationaryTraceMean K N (fun ys ↦
      eventIndicator (hitsAt (range (N+1)) (networkNeighborhood G M xs.toFinset) ys))) ≤
      (N+1 : ℝ)^2*rootedBallBound D M/(Fintype.card V : ℝ) := by
  apply le_trans _ (stationary_const symm row N _).le
  unfold stationaryTraceMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro xs _
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg nn _)
  have size := (card_networkNeighborhood G cap M (List.ofFn xs).toFinset).trans
    (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
  simp only [List.length_ofFn] at size
  apply (stationary_hitsAt_le K symm nn row N _ _ (fun j hj ↦ Nat.le_of_lt_succ (mem_range.mp hj))).trans
  rw [card_range]
  have sz : (((networkNeighborhood G M (List.ofFn xs).toFinset).card : ℕ) : ℝ) ≤
      (N+1 : ℝ)*rootedBallBound D M := by exact_mod_cast size
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (N+1 : ℝ)*((N+1)*rootedBallBound D M) := mul_le_mul_of_nonneg_left sz (by positivity)
    _ = _ := by ring

def lateReturnNearStart (G : SimpleGraph V) (M L H : ℕ) (xs : List V) : Prop :=
  ∃ u,xs.head? = some u ∧ hitsAt (Ioc L H) (ballFinset G u M) xs

open private walkMean_start from Erdos64.ExpanderArcOccurrences
open private stationary_suffix from Erdos64.ExpanderWindowCovariance

/-- The earlier position becomes the start of a stationary suffix; only
lags strictly greater than L are counted. -/
theorem same_walk_close_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D) (M L N : ℕ)
    (mix : ∀ j ≥ L,∀ a x, |(Fintype.card V : ℝ)*(K^j) a x-1| ≤ 1/3) :
    stationaryTraceMean K N (fun xs ↦ eventIndicator
      (∃ i ∈ range (N+1),lateReturnNearStart G M L (N-i) (xs.drop i))) ≤
      (N+1 : ℝ)^2*rootedBallBound D M*(4/(3*(Fintype.card V : ℝ))) := by
  let C := (N+1 : ℝ)*rootedBallBound D M*(4/(3*(Fintype.card V : ℝ)))
  apply (stationary_union_bound K nn N (range (N+1)) _).trans
  calc
    _ ≤ ∑ _i ∈ range (N+1),C := by
      apply sum_le_sum
      intro i hi
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      have cut := stationary_suffix K symm row i (N-i) (fun xs ↦ eventIndicator (lateReturnNearStart G M L (N-i) xs))
      rw [Nat.add_sub_of_le le] at cut
      rw [cut]
      apply le_trans _ (stationary_const symm row (N-i) C).le
      simp only [stationary_right K symm,walkMean_const K row]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum; intro u _
      have eq := walkMean_start K (N-i) u (fun xs ↦ eventIndicator (lateReturnNearStart G M L (N-i) xs))
        (fun xs ↦ eventIndicator (hitsAt (Ioc L (N-i)) (ballFinset G u M) xs))
        (by intro ys; simp [lateReturnNearStart])
      rw [eq]
      apply (walk_hitsAt_le K nn row _ _ _ _ (fun j hj ↦ (mem_Ioc.mp hj).2)
        (d := 4/(3*(Fintype.card V : ℝ))) ?_).trans
      · have count : (Ioc L (N-i)).card ≤ N+1 := by rw [Nat.card_Ioc]; omega
        have count' : ((Ioc L (N-i)).card : ℝ) ≤ N+1 := by exact_mod_cast count
        dsimp [C]
        gcongr
        exact card_ballFinset_le G cap u M
      · intro j hj x _
        have hi := (abs_le.mp (mix j (mem_Ioc.mp hj).1.le u x)).2
        apply (le_div_iff₀ (by positivity)).2
        linarith
    _ = _ := by simp [C]; ring

end Erdos64.ExpanderExactCycles
