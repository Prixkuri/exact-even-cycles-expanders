import Erdos64.ExpanderStoppedOccurrences

namespace Erdos64.ExpanderExactCycles

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)

/-- Condition the free trajectory from u on being at v at its final time. -/
noncomputable def bridgeMean (N : ℕ) (u v : V) (F : List V → ℝ) : ℝ :=
  walkMean K N u (fun zs ↦ eventIndicator (zs[N]? = some v) * F zs) / (K^N) u v

theorem bridgeMean_one (row : ∀ u, ∑ v,K u v = 1) {N : ℕ} {u v : V}
    (pos : 0 < (K^N) u v) : bridgeMean K N u v (fun _ ↦ 1) = 1 := by
  simp only [bridgeMean,mul_one,walkMean_vertex K row (le_refl N),div_self pos.ne']

open private stationary_right from Erdos64.ExpanderWindowCovariance
open private walkMean_congr walkMean_mono walkMean_sum walkMean_const from Erdos64.ExpanderWalkWindows

/-- Comparison after sampling the two endpoints independently. It applies
also with the two endpoint laws fixed by the previously observed prefixes. -/
theorem mixed_bridge_le_stationary [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u, ∑ v,K u v = 1) (N : ℕ) (p q : V → ℝ)
    (qn : ∀ u, 0 ≤ q u)
    (ph : ∀ u,p u ≤ 4/(3*(Fintype.card V : ℝ))) (qh : ∀ u,q u ≤ 4/(3*(Fintype.card V : ℝ)))
    (lower : ∀ u v,2/(3*(Fintype.card V : ℝ)) ≤ (K^N) u v)
    (F : List V → ℝ) (nonneg : ∀ zs,0 ≤ F zs) :
    ∑ u, ∑ v, p u * q v * bridgeMean K N u v F ≤ (8/3 : ℝ)*stationaryTraceMean K N F := by
  classical
  let n : ℝ := Fintype.card V
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let mass (u v : V) := walkMean K N u (fun zs ↦ eventIndicator (zs[N]? = some v)*F zs)
  have massnn (u v) : 0 ≤ mass u v := by
    rw [← walkMean_const K row N u 0]
    apply walkMean_mono K nn
    intro zs _
    exact mul_nonneg (by unfold eventIndicator; split <;> norm_num) (nonneg _)
  have total (u) : ∑ v,mass u v = walkMean K N u F := by
    unfold mass
    rw [← walkMean_sum K N u univ]
    apply walkMean_congr
    intro zs len
    have valid : N < zs.length := by omega
    simp [List.getElem?_eq_getElem valid,eventIndicator]
  have each (u v) : p u*q v/(K^N) u v ≤ (8/3)/n := by
    have den := lower u v
    change 2/(3*n) ≤ _ at den
    apply (div_le_iff₀ ((by positivity : 0 < 2/(3*n)).trans_le den)).2
    calc
      _ ≤ (4/(3*n))*(4/(3*n)) := mul_le_mul (ph u) (qh v) (qn v) (by positivity)
      _ = (8/3/n)*(2/(3*n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left den (by positivity)
  calc
    _ ≤ ∑ u,∑ v,((8/3)/n)*mass u v := by
      apply sum_le_sum; intro u _
      apply sum_le_sum; intro v _
      exact (show p u*q v*bridgeMean K N u v F = (p u*q v/(K^N) u v)*mass u v by
        unfold bridgeMean mass; ring).trans_le (mul_le_mul_of_nonneg_right (each u v) (massnn u v))
    _ = _ := by simp_rw [← mul_sum,total]; rw [stationary_right K symm]; dsimp [n]; ring

open private stationary_suffix from Erdos64.ExpanderWindowCovariance

theorem stationary_time_vertex (symm : K.IsSymm) (row : ∀ u, ∑ v,K u v = 1)
    {j N : ℕ} (within : j ≤ N) (v : V) :
    stationaryTraceMean K N (fun zs ↦ eventIndicator (zs[j]? = some v)) =
      1/(Fintype.card V : ℝ) := by
  have cut := stationary_suffix K symm row j (N-j) (fun ys ↦ eventIndicator (ys[0]? = some v))
  simp only [Nat.add_sub_of_le within,List.getElem?_drop,Nat.add_zero] at cut
  rw [cut,stationary_right K symm]
  simp [walkMean_vertex K row (Nat.zero_le _),Matrix.one_apply]

/-- The bridge can hit the already exposed set at either endpoint or at
any interior time. No independence between its visits is needed. -/
theorem mixed_bridge_hits_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u, ∑ v,K u v = 1) (N : ℕ) (p q : V → ℝ) (qn : ∀ u,0 ≤ q u)
    (ph : ∀ u,p u ≤ 4/(3*(Fintype.card V : ℝ))) (qh : ∀ u,q u ≤ 4/(3*(Fintype.card V : ℝ)))
    (lower : ∀ u v,2/(3*(Fintype.card V : ℝ)) ≤ (K^N) u v) (A : Finset V) :
    ∑ u, ∑ v,p u*q v*bridgeMean K N u v (fun zs ↦ eventIndicator
      (∃ j ∈ range (N+1),∃ x ∈ A,zs[j]? = some x)) ≤
        (8/3 : ℝ)*((N+1)*A.card/(Fintype.card V : ℝ)) := by
  apply (mixed_bridge_le_stationary K symm nn row N p q qn ph qh lower _
    (fun _ ↦ by unfold eventIndicator; split <;> norm_num)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (stationary_union_bound K nn N (range (N+1)) (fun j zs ↦ ∃ x ∈ A,zs[j]? = some x)).trans
  calc
    _ ≤ ∑ j ∈ range (N+1), ∑ x ∈ A,
        stationaryTraceMean K N (fun zs ↦ eventIndicator (zs[j]? = some x)) :=
      sum_le_sum fun j _ ↦ stationary_union_bound K nn N A (fun x zs ↦ zs[j]? = some x)
    _ = _ := by
      rw [sum_congr rfl (fun j hj ↦ sum_congr rfl (fun x _ ↦
        stationary_time_vertex K symm row (Nat.le_of_lt_succ (mem_range.mp hj)) x))]
      simp [div_eq_mul_inv]; ring

/-- Conditional on the two stopped endpoints a and b, each extension has
length L and the bridge between the new endpoints has length 2L. -/
theorem extension_bridge_hits_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u, ∑ v,K u v = 1) (L : ℕ) (a b : V)
    (mix : ∀ t ≥ L,∀ u v, |(Fintype.card V : ℝ)*(K^t) u v-1| ≤ 1/3) (A : Finset V) :
    ∑ u, ∑ v,(K^L) a u*(K^L) b v*bridgeMean K (2*L) u v (fun zs ↦ eventIndicator
      (∃ j ∈ range (2*L+1),∃ x ∈ A,zs[j]? = some x)) ≤
        (8/3 : ℝ)*(((2*L : ℕ)+1)*A.card/(Fintype.card V : ℝ)) := by
  have pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have bounds (t : ℕ) (ht : L ≤ t) (u v : V) :
      2/(3*(Fintype.card V : ℝ)) ≤ (K^t) u v ∧ (K^t) u v ≤ 4/(3*(Fintype.card V : ℝ)) := by
    obtain ⟨lo,hi⟩ := abs_le.mp (mix t ht u v)
    constructor
    · apply (div_le_iff₀ (by positivity)).2; linarith
    · apply (le_div_iff₀ (by positivity)).2; linarith
  simpa using mixed_bridge_hits_le K symm nn row (2*L) ((K^L) a) ((K^L) b)
    (fun v ↦ (by positivity : 0 ≤ 2/(3*(Fintype.card V : ℝ))).trans (bounds L le_rfl b v).1)
    (fun v ↦ (bounds L le_rfl a v).2) (fun v ↦ (bounds L le_rfl b v).2)
    (fun u v ↦ (bounds (2*L) (by omega) u v).1) A

end Erdos64.ExpanderExactCycles
