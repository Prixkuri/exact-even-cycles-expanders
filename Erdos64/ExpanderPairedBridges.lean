import Erdos64.ExpanderClosingBridges

namespace Erdos64.ExpanderExactCycles

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)

open private walkMean_mono walkMean_add walkMean_scale power_nonneg from Erdos64.ExpanderWalkWindows

private theorem bridge_const (row : ∀ u, ∑ v,K u v = 1) {N : ℕ} {u v : V}
    (pos : 0 < (K^N) u v) (c : ℝ) : bridgeMean K N u v (fun _ ↦ c) = c := by
  unfold bridgeMean
  simp_rw [mul_comm (eventIndicator _) c]
  rw [walkMean_scale,walkMean_vertex K row (le_refl N)]
  field_simp

private theorem bridge_mono (nn : ∀ u v,0 ≤ K u v) {N : ℕ} {u v : V} {F J : List V → ℝ}
    (h : ∀ zs,F zs ≤ J zs) : bridgeMean K N u v F ≤ bridgeMean K N u v J := by
  apply div_le_div_of_nonneg_right _ (power_nonneg K nn ..)
  apply walkMean_mono K nn
  intro zs _
  exact mul_le_mul_of_nonneg_left (h zs) (by unfold eventIndicator; split <;> norm_num)

private theorem bridge_add {N : ℕ} {u v : V} (F J : List V → ℝ) :
    bridgeMean K N u v (fun xs ↦ F xs + J xs) = bridgeMean K N u v F + bridgeMean K N u v J := by
  unfold bridgeMean
  simp only [mul_add,walkMean_add,add_div]

private theorem bridge_pair_union (row : ∀ u, ∑ v,K u v = 1) (nn : ∀ u v,0 ≤ K u v)
    {N : ℕ} {u v w : V} (uv : 0 < (K^N) u v) (uw : 0 < (K^N) u w) (P : List V → Prop) :
    bridgeMean K N u v (fun xs ↦ bridgeMean K N u w (fun ys ↦ eventIndicator (P xs ∨ P ys))) ≤
      bridgeMean K N u v (fun xs ↦ eventIndicator (P xs)) +
      bridgeMean K N u w (fun ys ↦ eventIndicator (P ys)) := by
  let c := bridgeMean K N u w (fun ys ↦ eventIndicator (P ys))
  calc
    _ ≤ bridgeMean K N u v (fun xs ↦ eventIndicator (P xs)+c) := by
      apply bridge_mono K nn
      intro xs
      calc
        _ ≤ bridgeMean K N u w (fun ys ↦ eventIndicator (P xs)+eventIndicator (P ys)) := by
          apply bridge_mono K nn
          intro ys
          by_cases h : P xs <;> by_cases g : P ys <;> simp [eventIndicator,h,g]
        _ = _ := by rw [bridge_add,bridge_const K row uw]
    _ = _ := by rw [bridge_add,bridge_const K row uv]

theorem extension_row (row : ∀ u, ∑ v,K u v = 1) (L : ℕ) (a : V) : ∑ u,(K^L) a u = 1 := by
  induction L generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ L ih =>
    simp only [pow_succ' K L,Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum,ih,mul_one]
    exact row _

/-- The two bridges share the new endpoint of the first extension. Their
paths are drawn independently only after all three new endpoints are fixed. -/
noncomputable def pairedBridgeMean (L : ℕ) (a b c : V) (F : List V → List V → ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ w, (K^L) a u*(K^L) b v*(K^L) c w *
    bridgeMean K (2*L) u v (fun xs ↦ bridgeMean K (2*L) u w (F xs))

theorem pairedBridge_hits_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u, ∑ v,K u v = 1) (L : ℕ) (a b c : V)
    (mix : ∀ t ≥ L,∀ u v, |(Fintype.card V : ℝ)*(K^t) u v-1| ≤ 1/3) (A : Finset V) :
    let hit (zs : List V) := ∃ j ∈ range (2*L+1),∃ x ∈ A,zs[j]? = some x
    pairedBridgeMean K L a b c (fun xs ys ↦ eventIndicator (hit xs ∨ hit ys)) ≤
      (16/3 : ℝ)*(((2*L : ℕ)+1)*A.card/(Fintype.card V : ℝ)) := by
  classical
  intro hit
  let M := K^L
  let H (u v : V) := bridgeMean K (2*L) u v (fun xs ↦ eventIndicator (hit xs))
  have pos (u v : V) : 0 < (K^(2*L)) u v := by
    have lo := (abs_le.mp (mix (2*L) (by omega) u v)).1
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _) h]
  have rows (u) : ∑ v,M u v = 1 := extension_row K row L u
  have collapse (u v) : ∑ w,M a u*M b v*M c w*(H u v+H u w) =
      M a u*M b v*H u v + M b v*(∑ w,M a u*M c w*H u w) := by
    simp_rw [mul_add,sum_add_distrib]
    congr 1
    · rw [← sum_mul,← mul_sum,rows,mul_one]
    · rw [mul_sum]; apply sum_congr rfl; intro w _; ring
  calc
    _ ≤ ∑ u,∑ v,∑ w,M a u*M b v*M c w*(H u v+H u w) := by
      apply sum_le_sum; intro u _
      apply sum_le_sum; intro v _
      apply sum_le_sum; intro w _
      exact mul_le_mul_of_nonneg_left (bridge_pair_union K row nn (pos u v) (pos u w) hit)
        (mul_nonneg (mul_nonneg (power_nonneg K nn ..) (power_nonneg K nn ..)) (power_nonneg K nn ..))
    _ = (∑ u,∑ v,M a u*M b v*H u v) + ∑ u,∑ w,M a u*M c w*H u w := by
      simp_rw [collapse,sum_add_distrib,← sum_mul,rows,one_mul]
    _ ≤ _ := by
      have left := extension_bridge_hits_le K symm nn row L a b mix A
      have right := extension_bridge_hits_le K symm nn row L a c mix A
      exact (add_le_add left right).trans_eq (by ring)

open private ballFinset mem_ballFinset card_ballFinset_le from Erdos64.ExpanderRootedBallLaws

/-- The vertices of the initial network and the radius-M neighborhoods
of the three stopped prefixes, with all repetitions removed. -/
noncomputable def exposedVertices (G : SimpleGraph V) (M : ℕ) (U : Finset V) (xs ys zs : List V) :
    Finset V := U ∪ (xs ++ ys ++ zs).toFinset.biUnion (fun u ↦ ballFinset G u M)

theorem mem_exposedVertices (G : SimpleGraph V) (M : ℕ) (U : Finset V) (xs ys zs : List V) (x : V) :
    x ∈ exposedVertices G M U xs ys zs ↔ x ∈ U ∨
      ∃ u ∈ xs ++ ys ++ zs,G.edist u x ≤ (M : ENat) := by
  simp [exposedVertices,mem_ballFinset]

theorem card_exposedVertices (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (M : ℕ) (U : Finset V) (xs ys zs : List V) :
    (exposedVertices G M U xs ys zs).card ≤
      U.card + (xs.length+ys.length+zs.length)*rootedBallBound D M := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply (card_biUnion_le ..).trans
  calc
    _ ≤ ∑ _u ∈ (xs ++ ys ++ zs).toFinset, rootedBallBound D M :=
      sum_le_sum fun u _ ↦ card_ballFinset_le G cap u M
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa [Nat.add_assoc] using (List.toFinset_card_le (xs++ys++zs)))

theorem pairedBridge_hits_exposed_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u, ∑ v,K u v = 1) (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (M L N : ℕ) (a b c : V) (mix : ∀ t ≥ L,∀ u v, |(Fintype.card V : ℝ)*(K^t) u v-1| ≤ 1/3)
    (U : Finset V) (xs ys zs : List V) (net : U.card ≤ 4*L+1)
    (hx : xs.length ≤ N+1) (hy : ys.length ≤ N+1) (hz : zs.length ≤ N+1) :
    let hit (ws : List V) := ∃ j ∈ range (2*L+1),∃ x ∈ exposedVertices G M U xs ys zs,ws[j]? = some x
    pairedBridgeMean K L a b c (fun p q ↦ eventIndicator (hit p ∨ hit q)) ≤
      (16/3 : ℝ)*(((2*L : ℕ)+1)*((4*L+1+3*(N+1)*rootedBallBound D M : ℕ) : ℝ)/
        (Fintype.card V : ℝ)) := by
  apply (pairedBridge_hits_le K symm nn row L a b c mix _).trans
  have size := (card_exposedVertices G cap M U xs ys zs).trans
    (Nat.add_le_add net (Nat.mul_le_mul_right (rootedBallBound D M)
      (show xs.length+ys.length+zs.length ≤ 3*(N+1) by omega)))
  gcongr

end Erdos64.ExpanderExactCycles
