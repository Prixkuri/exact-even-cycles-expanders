import Erdos64.ExpanderClosingCollisions

namespace Erdos64.ExpanderExactCycles

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)

structure ClosingSample (V : Type*) where
  first : List V
  second : List V
  third : List V
  initialLeft : List V
  initialRight : List V
  terminalLeft : List V
  terminalRight : List V

def TraceFrom (n : ℕ) (u : V) (xs : List V) : Prop :=
  xs.length = n+1 ∧ xs.head? = some u ∧ 0 < walkWeight K xs

def BridgeFromTo (n : ℕ) (u v : V) (xs : List V) : Prop :=
  TraceFrom K n u xs ∧ xs[n]? = some v

def ClosingSample.Valid (m T L N : ℕ) (a b c : V) (s : ClosingSample V) : Prop :=
  let E := extendedEndpoint (V := V) m T L
  TraceFrom K N a s.first ∧ TraceFrom K N b s.second ∧ TraceFrom K N c s.third ∧
  BridgeFromTo K (2*L) a b s.initialLeft ∧ BridgeFromTo K (2*L) a c s.initialRight ∧
  BridgeFromTo K (2*L) (E s.first a) (E s.second b) s.terminalLeft ∧
  BridgeFromTo K (2*L) (E s.first a) (E s.third c) s.terminalRight

noncomputable def closingMean (m T L N : ℕ) (a b c : V) (F : ClosingSample V → ℝ) :=
  let E := extendedEndpoint (V := V) m T L
  bridgeMean K (2*L) a b (fun p ↦ bridgeMean K (2*L) a c (fun q ↦
    threeWalkMean K N a b c (fun xs ys zs ↦
      bridgeMean K (2*L) (E xs a) (E ys b) (fun r ↦ bridgeMean K (2*L) (E xs a) (E zs c)
        (fun t ↦ F ⟨xs,ys,zs,p,q,r,t⟩)))))

open private walkMean_const from Erdos64.ExpanderWalkWindows
open private weight_nonneg from Erdos64.ExpanderWindowCovariance
open private bridge_const from Erdos64.ExpanderPairedBridges

omit [DecidableEq V] in
theorem walkMean_supported_mono (nn : ∀ u v,0 ≤ K u v) (n : ℕ) (u : V) {F J : List V → ℝ}
    (h : ∀ xs,TraceFrom K n u xs → F xs ≤ J xs) : walkMean K n u F ≤ walkMean K n u J := by
  simp only [walkMean_eq_sum_weight]
  apply sum_le_sum
  intro tail _
  have w := weight_nonneg nn (u :: List.ofFn tail)
  rcases w.eq_or_lt with e | pos
  · rw [← e]; simp
  · exact mul_le_mul_of_nonneg_left (h _ ⟨by simp,rfl,pos⟩) pos.le

theorem bridgeMean_supported_mono (nn : ∀ u v,0 ≤ K u v) {n : ℕ} {u v : V}
    (pos : 0 < (K^n) u v) {F J : List V → ℝ} (h : ∀ xs,BridgeFromTo K n u v xs → F xs ≤ J xs) :
    bridgeMean K n u v F ≤ bridgeMean K n u v J := by
  apply div_le_div_of_nonneg_right _ pos.le
  apply walkMean_supported_mono K nn
  intro xs hx
  by_cases endpt : xs[n]? = some v
  · simpa [eventIndicator,endpt] using h xs ⟨hx,endpt⟩
  · simp [eventIndicator,endpt]

theorem closingMean_supported_mono (nn : ∀ u v,0 ≤ K u v) {m T L N : ℕ} (a b c : V)
    (pos : ∀ u v,0 < (K^(2*L)) u v) {F J : ClosingSample V → ℝ}
    (bound : ∀ s,s.Valid K m T L N a b c → F s ≤ J s) :
    closingMean K m T L N a b c F ≤ closingMean K m T L N a b c J := by
  apply bridgeMean_supported_mono K nn (pos ..); intro p hp
  apply bridgeMean_supported_mono K nn (pos ..); intro q hq
  apply walkMean_supported_mono K nn; intro xs hx
  apply walkMean_supported_mono K nn; intro ys hy
  apply walkMean_supported_mono K nn; intro zs hz
  apply bridgeMean_supported_mono K nn (pos ..); intro r hr
  apply bridgeMean_supported_mono K nn (pos ..); intro t ht
  exact bound _ ⟨hx,hy,hz,hp,hq,hr,ht⟩

theorem closingMean_const (row : ∀ u,∑ v,K u v = 1) {m T L N : ℕ} (a b c : V)
    (pos : ∀ u v,0 < (K^(2*L)) u v) (d : ℝ) :
    closingMean K m T L N a b c (fun _ ↦ d) = d := by
  simp only [closingMean,threeWalkMean,bridge_const K row (pos ..),walkMean_const K row]

theorem exists_valid_of_closingMean_lt (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {m T L N : ℕ} (a b c : V) (pos : ∀ u v,0 < (K^(2*L)) u v) (bad : ClosingSample V → Prop)
    (small : closingMean K m T L N a b c (fun s ↦ eventIndicator (bad s)) < 1) :
    ∃ s,s.Valid K m T L N a b c ∧ ¬ bad s := by
  by_contra! all
  have le := closingMean_supported_mono K nn (m := m) (T := T) (N := N) a b c pos (F := fun _ ↦ (1:ℝ))
    (J := fun s ↦ eventIndicator (bad s)) (fun s hs ↦ by simp [eventIndicator,all s hs])
  rw [closingMean_const K row a b c pos] at le
  exact small.not_ge le

open private bridge_add from Erdos64.ExpanderPairedBridges
open private walkMean_add from Erdos64.ExpanderWalkWindows

theorem closingMean_add (m T L N : ℕ) (a b c : V) (F J : ClosingSample V → ℝ) :
    closingMean K m T L N a b c (fun s ↦ F s+J s) =
    closingMean K m T L N a b c F + closingMean K m T L N a b c J := by
  simp only [closingMean,threeWalkMean,bridge_add,walkMean_add]

theorem closingMean_walks (row : ∀ u,∑ v,K u v = 1) {m T L N : ℕ} (a b c : V)
    (pos : ∀ u v,0 < (K^(2*L)) u v) (F : List V → List V → List V → ℝ) :
    closingMean K m T L N a b c (fun s ↦ F s.first s.second s.third) =
      threeWalkMean K N a b c F := by
  simp only [closingMean,bridge_const K row (pos ..)]

noncomputable def uniformVertexMean (F : V → ℝ) := (∑ v,F v)/(Fintype.card V : ℝ)

noncomputable def stationaryClosingMean (m T L N : ℕ) (F : ClosingSample V → ℝ) :=
  uniformVertexMean fun a ↦ uniformVertexMean fun b ↦ uniformVertexMean fun c ↦
    closingMean K m T L N a b c F

omit [DecidableEq V] in
theorem uniformVertexMean_le [Nonempty V] {F : V → ℝ} {C : ℝ} (h : ∀ u,F u ≤ C) :
    uniformVertexMean F ≤ C := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2
  simpa [mul_comm] using sum_le_sum (s := univ) (fun u _ ↦ h u)

omit [DecidableEq V] in
theorem uniformVertexMean_const [Nonempty V] (C : ℝ) : uniformVertexMean (fun _ : V ↦ C) = C := by
  unfold uniformVertexMean
  simp [Fintype.card_ne_zero]

theorem exists_valid_of_stationaryClosingMean_lt [Nonempty V] (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v)
    (bad : ClosingSample V → Prop)
    (small : stationaryClosingMean K m T L N (fun s ↦ eventIndicator (bad s)) < 1) :
    ∃ a b c s,s.Valid K m T L N a b c ∧ ¬bad s := by
  by_contra! h
  have lower (a b c : V) : 1 ≤ closingMean K m T L N a b c (fun s ↦ eventIndicator (bad s)) := by
    by_contra! low
    obtain ⟨s,valid,good⟩ := exists_valid_of_closingMean_lt K nn row a b c pos bad low
    exact good (h a b c s valid)
  have avg {F : V → ℝ} (hf : ∀ u,1 ≤ F u) : 1 ≤ uniformVertexMean F := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2
    simpa using sum_le_sum (s := univ) (fun u _ ↦ hf u)
  exact small.not_ge (avg fun a ↦ avg fun b ↦ avg fun c ↦ lower a b c)

open private stationary_right from Erdos64.ExpanderWindowCovariance
open private walkMean_scale walkMean_sum from Erdos64.ExpanderWalkWindows

omit [DecidableEq V] in
private theorem uniform_walk_comm (N : ℕ) (u : V) (F : V → List V → ℝ) :
    uniformVertexMean (fun v ↦ walkMean K N u (F v)) =
      walkMean K N u (fun xs ↦ uniformVertexMean (fun v ↦ F v xs)) := by
  simp only [uniformVertexMean,div_eq_inv_mul,walkMean_scale,walkMean_sum]

/-- Ignoring the four bridges recovers exactly the product law of the
three stationary trajectories, including events depending on complete paths. -/
theorem stationaryClosingMean_walks (symm : K.IsSymm) (row : ∀ u,∑ v,K u v = 1)
    {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v) (F : List V → List V → List V → ℝ) :
    stationaryClosingMean K m T L N (fun s ↦ F s.first s.second s.third) =
    stationaryTraceMean K N (fun xs ↦ stationaryTraceMean K N (fun ys ↦ stationaryTraceMean K N (F xs ys))) := by
  simp only [stationaryClosingMean,closingMean_walks K row _ _ _ pos,threeWalkMean]
  simp_rw [uniform_walk_comm]
  simp only [uniformVertexMean,stationary_right K symm]

open private lazyKernel_nonneg from Erdos64.ExpanderMixing

theorem TraceFrom.lazy_chain (G : SimpleGraph V) [DecidableRel G.Adj] {D n : ℕ} {u : V} {xs : List V}
    (positive : 0 < D) (cap : ∀ z,G.degree z ≤ D)
    (valid : TraceFrom (lazyKernel G D) n u xs) : xs.IsChain (fun x y ↦ x = y ∨ G.Adj x y) := by
  have h := valid.2.2
  clear valid
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b bs =>
      change 0 < lazyKernel G D a b * walkWeight (lazyKernel G D) (b::bs) at h
      have tail := pos_of_mul_pos_right h (lazyKernel_nonneg G positive cap a b)
      have edge : a = b ∨ G.Adj a b := by
        by_contra! bad
        simp [lazyKernel,bad.1,bad.2] at h
      exact (ih tail).cons' (by simpa using edge)

end Erdos64.ExpanderExactCycles
