import Erdos64.ExpanderDegreePairCollisions
import Erdos64.ExpanderPairedBridges

namespace Erdos64.ExpanderDegreeMoments

open ExpanderExactCycles Finset SimpleGraph
open scoped Classical
open private walkMean_mono walkMean_congr walkMean_sum walkMean_const from Erdos64.ExpanderWalkWindows
open private indicator_nn from Erdos64.ExpanderDegreeRetention
open private bridge_pair_union from Erdos64.ExpanderPairedBridges
open private power_nonneg from Erdos64.ExpanderWalkWindows

variable {V : Type*} [Fintype V]

/-- Independent endpoint laws dominated by stationary mass give a bounded
density of the conditional bridge relative to the stationary free trajectory. -/
theorem degree_mixed_bridge_bound [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ)
    (nn : ∀ u v, 0 ≤ K u v) (row : ∀ u, ∑ v,K u v = 1)
    (p q : V → ℝ) (πpos : ∀ u,0 < π u) (qn : ∀ u,0 ≤ q u)
    {a b c : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (cp : 0 < c)
    (pmax : ∀ u,p u ≤ a*π u) (qmax : ∀ u,q u ≤ b*π u)
    (N : ℕ) (lower : ∀ u v,c*π v ≤ (K^N) u v)
    (F : List V → ℝ) (nonneg : ∀ zs,0 ≤ F zs) :
    (∑ u,∑ v,p u*q v*bridgeMean K N u v F) ≤ (a*b/c)*weightedTraceMean π K N F := by
  let mass (u v : V) := walkMean K N u (fun zs ↦ eventIndicator (zs[N]? = some v)*F zs)
  have massNN (u v) : 0 ≤ mass u v := by
    rw [← walkMean_const K row N u 0]
    exact walkMean_mono K nn (fun zs _ ↦ mul_nonneg (indicator_nn _) (nonneg zs))
  have total (u) : ∑ v,mass u v = walkMean K N u F := by
    unfold mass
    rw [← walkMean_sum K N u univ]
    apply walkMean_congr
    intro zs len
    have valid : N < zs.length := by omega
    simp [List.getElem?_eq_getElem valid,eventIndicator,ite_mul]
  have each (u v) : p u*q v/(K^N) u v ≤ (a*b/c)*π u := by
    have den := lower u v
    have positive : 0 < (K^N) u v := (mul_pos cp (πpos v)).trans_le den
    apply (div_le_iff₀ positive).mpr
    calc
      _ ≤ (a*π u)*(b*π v) := mul_le_mul (pmax u) (qmax v) (qn v) (mul_nonneg an (πpos u).le)
      _ = ((a*b/c)*π u)*(c*π v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left den (mul_nonneg (div_nonneg (mul_nonneg an bn) cp.le) (πpos u).le)
  calc
    _ ≤ ∑ u,∑ v,((a*b/c)*π u)*mass u v := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      exact (show p u*q v*bridgeMean K N u v F = (p u*q v/(K^N) u v)*mass u v by
        unfold bridgeMean mass
        ring).trans_le (mul_le_mul_of_nonneg_right (each u v) (massNN u v))
    _ = _ := by
      simp_rw [mul_assoc,← mul_sum,total]
      rfl

/-- The weighted cost of meeting a fixed exposed set on a free stationary
trajectory counts its mass once per possible time. -/
theorem degree_stationary_hits_bound [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ)
    (bal : Balanced π K) (nnπ : ∀ u,0 ≤ π u)
    (nnK : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    (N : ℕ) (S : Finset V) :
    weightedTraceMean π K N (fun zs ↦ eventIndicator
      (∃ j ∈ range (N+1), ∃ x ∈ S, zs[j]? = some x)) ≤
        (N+1) * (∑ x ∈ S,π x) := by
  apply (weighted_union_bound π K nnπ nnK N _ (fun j zs ↦ ∃ x ∈ S,zs[j]? = some x)).trans
  calc
    _ ≤ ∑ j ∈ range (N+1),∑ x ∈ S, weightedTraceMean π K N (fun zs ↦
        eventIndicator (zs[j]? = some x)) :=
      sum_le_sum fun j _ ↦ weighted_union_bound π K nnπ nnK N S (fun x zs ↦ zs[j]? = some x)
    _ = _ := by
      have point (j) (hj : j ≤ N) (x : V) :
          weightedTraceMean π K N (fun zs ↦ eventIndicator (zs[j]? = some x)) = π x := by
        have factor (zs : List V) :
            eventIndicator (zs[j]? = some x) = (zs[j]?).elim 0 fun y ↦ eventIndicator (y = x) := by
          cases zs[j]? <;> simp [eventIndicator]
        simp_rw [factor]
        rw [weightedTraceMean_vertex_score π K bal row hj]
        simp [eventIndicator,mul_ite]
      rw [sum_congr rfl (fun j hj ↦ sum_congr rfl (fun x _ ↦ point j (Nat.le_of_lt_succ (mem_range.mp hj)) x))]
      simp [Nat.cast_add]

/-- The endpoint density bounds used for closure. -/
def RelativeMixing [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ) (L : ℕ) : Prop :=
  ∀ t ≥ L, ∀ u v, (2/3)*π v ≤ (K^t) u v ∧ (K^t) u v ≤ (4/3)*π v

theorem relativeMixing_of_abs [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ) (L : ℕ)
    (abs : ∀ t ≥ L, ∀ u v, |(K^t) u v - π v| ≤ π v/3) : RelativeMixing π K L := by
  intro t ht u v
  have ⟨lo,hi⟩ := abs_le.mp (abs t ht u v)
  constructor <;> linarith

theorem RelativeMixing.bridge_pos [DecidableEq V] {π : V → ℝ} {K : Matrix V V ℝ} {L : ℕ}
    (mix : RelativeMixing π K L) (πpos : ∀ u,0 < π u) (u v : V) :
    0 < (K^(2*L)) u v :=
  (mul_pos (by norm_num : 0 < (2/3 : ℝ)) (πpos v)).trans_le (mix _ (by omega) u v).1

theorem degree_extension_bridge_hits_bound [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ)
    (bal : Balanced π K) (πpos : ∀ u,0 < π u)
    (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {L : ℕ} (mix : RelativeMixing π K L) (a b : V) (S : Finset V) :
    (∑ u,∑ v,(K^L) a u*(K^L) b v*bridgeMean K (2*L) u v
      (fun zs ↦ eventIndicator (∃ j ∈ range (2*L+1),∃ x ∈ S,zs[j]? = some x))) ≤
        (8/3 : ℝ)*(((2*L : ℕ):ℝ)+1)*(∑ x ∈ S,π x) := by
  have est := degree_mixed_bridge_bound π K nn row ((K^L) a) ((K^L) b) πpos
    (power_nonneg K nn L b) (a := 4/3) (b := 4/3) (c := 2/3) (by norm_num) (by norm_num)
    (by norm_num) (fun u ↦ (mix L le_rfl a u).2) (fun v ↦ (mix L le_rfl b v).2)
    (2*L) (fun u v ↦ (mix _ (by omega) u v).1)
    (fun zs ↦ eventIndicator (∃ j ∈ range (2*L+1),∃ x ∈ S,zs[j]? = some x))
    (fun _ ↦ indicator_nn _)
  refine est.trans ?_
  rw [show (4/3 : ℝ)*(4/3)/(2/3) = (8/3) by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (degree_stationary_hits_bound π K bal (fun u ↦ (πpos u).le)
    nn row (2*L) S) (by norm_num)

theorem degree_paired_bridge_hits_bound [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ)
    (bal : Balanced π K) (πpos : ∀ u,0 < π u)
    (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {L : ℕ} (mix : RelativeMixing π K L) (a b c : V) (S : Finset V) :
    let hit (zs : List V) := ∃ j ∈ range (2*L+1),∃ x ∈ S,zs[j]? = some x
    pairedBridgeMean K L a b c (fun xs ys ↦ eventIndicator (hit xs ∨ hit ys)) ≤
      (16/3 : ℝ)*(((2*L : ℕ):ℝ)+1)*(∑ x ∈ S,π x) := by
  intro hit
  let M := K^L
  let H (u v : V) := bridgeMean K (2*L) u v (fun xs ↦ eventIndicator (hit xs))
  have pos (u v : V) : 0 < (K^(2*L)) u v := mix.bridge_pos πpos u v
  have rows (u) : ∑ v,M u v = 1 := extension_row K row L u
  have collapse (u v) : ∑ w,M a u*M b v*M c w*(H u v+H u w) =
      M a u*M b v*H u v + M b v*(∑ w,M a u*M c w*H u w) := by
    simp_rw [mul_add,sum_add_distrib]
    congr 1
    · rw [← sum_mul,← mul_sum,rows,mul_one]
    · rw [mul_sum]
      apply sum_congr rfl
      intro w _
      ring
  calc
    _ ≤ ∑ u,∑ v,∑ w,M a u*M b v*M c w*(H u v+H u w) := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      apply sum_le_sum
      intro w _
      exact mul_le_mul_of_nonneg_left (bridge_pair_union K row nn (pos u v) (pos u w) hit)
        (mul_nonneg (mul_nonneg (power_nonneg K nn ..) (power_nonneg K nn ..)) (power_nonneg K nn ..))
    _ = (∑ u,∑ v,M a u*M b v*H u v) + ∑ u,∑ w,M a u*M c w*H u w := by
      simp_rw [collapse,sum_add_distrib,← sum_mul,rows,one_mul]
    _ ≤ _ := by
      have left := degree_extension_bridge_hits_bound π K bal πpos nn row mix a b S
      have right := degree_extension_bridge_hits_bound π K bal πpos nn row mix a c S
      exact (add_le_add left right).trans_eq (by ring)

omit [Fintype V] in
private theorem list_score_sum (F : V → ℝ) (zs : List V) :
    (zs.map F).sum = ∑ j ∈ range zs.length, (zs[j]?).elim 0 F := by
  induction zs with
  | nil => simp
  | cons u zs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,sum_range_succ',
      List.getElem?_cons_zero,Option.elim_some,List.getElem?_cons_succ,ih]
    ac_rfl

theorem weighted_trace_sum_vertices [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ)
    (bal : Balanced π K) (row : ∀ u,∑ v,K u v = 1) (N : ℕ) (F : V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ (zs.map F).sum) =
      (N+1)*(∑ u,π u * F u) := by
  have eq : weightedTraceMean π K N (fun zs ↦ (zs.map F).sum) =
      weightedTraceMean π K N (fun zs ↦ ∑ j ∈ range (N+1), (zs[j]?).elim 0 F) := by
    unfold weightedTraceMean
    apply sum_congr rfl
    intro u _
    congr 1
    apply walkMean_congr
    intro zs len
    rw [list_score_sum,len]
  rw [eq,weightedTraceMean_sum]
  rw [sum_congr rfl (fun j hj ↦ weightedTraceMean_vertex_score π K bal row
    (Nat.le_of_lt_succ (mem_range.mp hj)) F)]
  simp [Nat.cast_add]

theorem stationary_bridge_sum_vertices [DecidableEq V] (π : V → ℝ) (K : Matrix V V ℝ)
    (bal : Balanced π K) (πpos : ∀ u,0 < π u)
    (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {L : ℕ} (mix : RelativeMixing π K L) (F : V → ℝ) (good : ∀ u,0 ≤ F u) :
    ∑ a,∑ b,π a * π b * bridgeMean K (2*L) a b (fun zs ↦ (zs.map F).sum) ≤
      (3/2 : ℝ)*(((2*L : ℕ):ℝ)+1)*(∑ u,π u * F u) := by
  have est := degree_mixed_bridge_bound π K nn row π π πpos (fun u ↦ (πpos u).le)
    (a := 1) (b := 1) (c := 2/3) (by norm_num) (by norm_num) (by norm_num)
    (fun u ↦ by simp) (fun u ↦ by simp) (2*L) (fun u v ↦ (mix _ (by omega) u v).1)
    (fun zs ↦ (zs.map F).sum) (fun zs ↦ List.sum_nonneg fun r hr ↦ by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
      exact good u)
  rw [weighted_trace_sum_vertices π K bal row] at est
  convert est using 1
  ring

end Erdos64.ExpanderDegreeMoments
