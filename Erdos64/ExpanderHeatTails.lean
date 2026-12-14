import Erdos64.ExpanderEscapeArcs
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Normed

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical

/-- Summing over late pairs of times costs at most the weighted series tail.
The factor `j+1` counts all ordered decompositions of the combined time. -/
theorem late_time_pairs_le_tail {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ) + 1) * envelope t))
    (n m k : ℕ) :
    (∑ s ∈ range (n+1), ∑ t ∈ range (m+1),
      if k < s ∨ k < t then envelope (s+t) else 0) ≤
        ∑' j : ℕ, ((j+k+1 : ℕ) + 1 : ℝ) * envelope (j+k+1) := by
  let pairs := ((range (n+1)) ×ˢ (range (m+1))).filter (fun p ↦ k < p.1 ∨ k < p.2)
  let times := Ico (k+1) (n+m+1)
  let time (p : ℕ × ℕ) := p.1 + p.2
  have maps {p} (hp : p ∈ pairs) : time p ∈ times := by
    simp only [pairs, mem_filter, mem_product, mem_range] at hp
    rw [show times = Ico (k+1) (n+m+1) from rfl, mem_Ico]
    dsimp [time]
    omega
  have fiber (j : ℕ) : pairs.filter (fun p ↦ time p = j) ⊆ Finset.antidiagonal j :=
    fun p hp ↦ Finset.mem_antidiagonal.mpr (mem_filter.mp hp).2
  calc
    _ = ∑ p ∈ pairs, envelope (time p) := by rw [sum_filter, sum_product]
    _ = ∑ j ∈ times, ∑ p ∈ pairs with time p = j, envelope (time p) :=
      (sum_fiberwise_of_maps_to (fun _ hp ↦ maps hp) _).symm
    _ ≤ ∑ j ∈ times, ((j : ℝ)+1) * envelope j := by
      apply sum_le_sum
      intro j _
      calc
        _ ≤ ∑ p ∈ Finset.antidiagonal j, envelope (time p) :=
          sum_le_sum_of_subset_of_nonneg (fiber j) (fun p _ _ ↦ nn (time p))
        _ = _ := by
          rw [sum_congr rfl (fun p hp ↦ congrArg envelope (Finset.mem_antidiagonal.mp hp)),
            sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      let J := times.image (fun j ↦ j-(k+1))
      have inv (j : ℕ) (hj : j ∈ times) : (j-(k+1))+k+1 = j := by
        have := (mem_Ico.mp hj).1
        omega
      let f (j : ℕ) := ((j+k+1 : ℕ) + 1 : ℝ) * envelope (j+k+1)
      have eq : (∑ j ∈ times, ((j : ℝ)+1) * envelope j) = ∑ j ∈ J, f j := by
        rw [sum_image]
        · exact sum_congr rfl (fun j hj ↦ by simp only [f, inv j hj])
        · intro i hi j hj same
          change i-(k+1) = j-(k+1) at same
          have a := inv i hi
          have b := inv j hj
          omega
      rw [eq]
      have tail : Summable f := by
        simpa only [Nat.add_assoc] using (summable_nat_add_iff (k+1)).mpr summable
      exact tail.sum_le_tsum J (fun j _ ↦ mul_nonneg (by positivity) (nn _))

open private indicator_ge_zero localWalkMean_mono_on_traces localLazyKernel_nonneg
  localLazyKernel_row localWalkMean_const localTwoWalkMean_sum from Erdos64.ExpanderEscapeArcs

/-- The union bound for late meetings retains the combined time of each pair.
It applies to any pointwise heat envelope, including an order-dependent one. -/
theorem localTwoWalkMean_late_meeting_le_sum
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (conn : G.Connected) {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {envelope : ℕ → ℝ}
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t)
    (n m k : ℕ) (u v : V) :
    localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      (∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) ≤
      ∑ s ∈ range (n+1), ∑ t ∈ range (m+1), if k < s ∨ k < t then envelope (s+t) else 0 := by
  let meet (s t : ℕ) (xs ys : List V) := eventIndicator
    ((k < s ∨ k < t) ∧ ∃ z, xs[s]? = some z ∧ ys[t]? = some z)
  have union :
      localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
        (∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) ≤
      localTwoWalkMean G D n m u v (fun xs ys ↦
        ∑ s ∈ range (n + 1), ∑ t ∈ range (m + 1), meet s t xs ys) := by
    unfold localTwoWalkMean
    have valid a b (_ : b ∈ lazySuccessors G a) : True := trivial
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    intro xs xlen _ _
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    intro ys ylen _ _
    dsimp only
    unfold eventIndicator
    split
    · rename_i hit
      obtain ⟨s, t, z, late, hx, hy⟩ := hit
      have hs : s ∈ range (n + 1) := by
        rw [mem_range, ← xlen]
        exact (List.getElem?_eq_some_iff.mp hx).1
      have ht : t ∈ range (m + 1) := by
        rw [mem_range, ← ylen]
        exact (List.getElem?_eq_some_iff.mp hy).1
      have one : meet s t xs ys = 1 := if_pos ⟨late, z, hx, hy⟩
      rw [← one]
      exact (single_le_sum (f := fun j ↦ meet s j xs ys) (fun _ _ ↦ indicator_ge_zero _) ht).trans
        (single_le_sum (f := fun i ↦ ∑ j ∈ range (m + 1), meet i j xs ys)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_ge_zero _) hs)
    · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_ge_zero _
  apply union.trans
  simp_rw [localTwoWalkMean_sum]
  apply sum_le_sum
  intro s hs
  apply sum_le_sum
  intro t ht
  by_cases late : k < s ∨ k < t
  · simp only [meet, late, true_and, if_true]
    rw [localTwoWalkMean_meeting_eq_heat G conn
      (Nat.le_of_lt_succ (mem_range.mp hs)) (Nat.le_of_lt_succ (mem_range.mp ht))]
    exact heat (s + t) u v
  · simp [meet, late, eventIndicator, localTwoWalkMean,
      localWalkMean_const (localLazyKernel_row G D)]

/-- A summable weighted heat envelope gives a cutoff independent of the
two starting vertices and the horizons. -/
theorem localTwoWalkMean_late_meeting_of_summable
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (conn : G.Connected) {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1) * envelope t))
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n m u v,
      localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
        (∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) < ε := by
  let weighted (t : ℕ) := ((t : ℝ)+1) * envelope t
  have limit : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, weighted (j+k+1)) atTop (𝓝 0) := by
    simpa only [Nat.add_assoc] using (tendsto_sum_nat_add weighted).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K, bound⟩ := eventually_atTop.mp ((tendsto_order.mp limit).2 ε positive)
  exact ⟨K, fun k hk n m u v ↦ (localTwoWalkMean_late_meeting_le_sum G conn dpos cap heat n m k u v).trans_lt
    ((late_time_pairs_le_tail nn summable n m k).trans_lt (bound k hk))⟩

/-- A uniform additive error in the heat kernel contributes at most one such
error per pair of times. The remaining contribution is the same series tail. -/
theorem localTwoWalkMean_late_meeting_le_error_add_tail
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (conn : G.Connected) {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1) * envelope t))
    {error : ℝ} (errorNonneg : 0 ≤ error)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ error + envelope t)
    (n m k : ℕ) (u v : V) :
    localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      (∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) ≤
      ((n : ℝ)+1)*((m : ℝ)+1)*error +
        ∑' j : ℕ, ((j+k+1 : ℕ) + 1 : ℝ) * envelope (j+k+1) := by
  refine (localTwoWalkMean_late_meeting_le_sum G conn dpos cap heat n m k u v).trans ?_
  calc
    _ ≤ ∑ s ∈ range (n+1), ∑ t ∈ range (m+1),
          (error + if k < s ∨ k < t then envelope (s+t) else 0) := by
      apply sum_le_sum
      intro s _
      apply sum_le_sum
      intro t _
      by_cases late : k < s ∨ k < t <;> simp [late, errorNonneg]
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_assoc]
      exact add_le_add_left
        (by simpa only [Nat.cast_add, Nat.cast_one] using late_time_pairs_le_tail nn summable n m k) _

open private localWalkMean_add localWalkMean_sum localWalkMean_vertex_truncate
  edist_le_of_lazyTrace finite_rootedBall singleWalkAvoidMass_of_prefix from Erdos64.ExpanderEscapeArcs

private theorem truncated_envelope_sum_le {envelope : ℕ → ℝ}
    (nn : ∀ t, 0 ≤ envelope t) (summable : Summable envelope) (R n : ℕ) :
     (∑ t ∈ range (n+1), if R ≤ t then envelope t else 0) ≤
      ∑' t : ℕ, envelope (t+R) := by
  let times := (range (n+1)).filter (R ≤ ·)
  have shift (i : ℕ) (hi : i ∈ times) : i-R+R = i :=
    Nat.sub_add_cancel (mem_filter.mp hi).2
  rw [← sum_filter]
  calc
    (∑ t ∈ times, envelope t) =
        ∑ t ∈ times.image (· - R), envelope (t+R) := by
      rw [sum_image]
      · exact sum_congr rfl (fun i hi ↦ by rw [shift i hi])
      · intro i hi j hj eq
        change i-R = j-R at eq
        rw [← shift i hi, ← shift j hj, eq]
    _ ≤ _ := ((summable_nat_add_iff R).mpr summable).sum_le_tsum _ (fun _ _ ↦ nn _)

/-- A summable heat envelope bounds the probability of a visit to a prescribed
finite set by the envelope tail starting at the distance to the set. -/
theorem singleWalkHitMass_le_of_summable
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t) (summable : Summable envelope)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t)
    (A : Finset V) (u : V) (R n : ℕ) (far : ∀ z ∈ A, (R : ENat) ≤ G.edist u z) :
    1 - singleWalkAvoidMass G D A u n ≤ (A.card : ℝ) * ∑' t : ℕ, envelope (t+R) := by
  let mean := localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
  let visit (z : V) (t : ℕ) (xs : List V) := eventIndicator (xs[t]? = some z)
  have valid a b (hb : b ∈ lazySuccessors G a) : a = b ∨ G.Adj a b := by
    simpa [lazySuccessors, eq_comm] using hb
  have union : mean (fun _ ↦ 1) ≤ mean (fun xs ↦
      eventIndicator (∀ z ∈ xs.tail, z ∉ A) +
        ∑ z ∈ A, ∑ t ∈ range (n + 1), if R ≤ t then visit z t xs else 0) := by
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    intro xs len head chain
    by_cases safe : ∀ z ∈ xs.tail, z ∉ A
    · simp only [eventIndicator, if_pos safe, le_add_iff_nonneg_right]
      exact sum_nonneg fun z _ ↦ sum_nonneg fun t _ ↦ by split <;> simp [visit, indicator_ge_zero]
    · push_neg at safe
      obtain ⟨z, hz, hzA⟩ := safe
      cases xs with
      | nil => simp at head
      | cons a xs =>
        change z ∈ xs at hz
        obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hz
        have hit : (a :: xs)[i + 1]? = some z := by
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hi, eq]
        have time : i + 1 ∈ range (n + 1) := by simp only [mem_range]; simp at len; omega
        have reach := (far z hzA).trans (edist_le_of_lazyTrace head chain hit)
        have after : R ≤ i + 1 := by exact_mod_cast reach
        have term : 1 ≤ ∑ t ∈ range (n + 1), if R ≤ t then visit z t (a :: xs) else 0 := by
          refine le_trans ?_ (single_le_sum (f := fun t ↦
            if R ≤ t then visit z t (a :: xs) else 0) (fun t _ ↦ ?_) time)
          · simp [after, visit, hit, eventIndicator]
          · dsimp only; split <;> simp [visit, indicator_ge_zero]
        have total := term.trans (single_le_sum (f := fun w ↦
          ∑ t ∈ range (n + 1), if R ≤ t then visit w t (a :: xs) else 0)
          (fun w _ ↦ sum_nonneg fun t _ ↦ by split <;> simp [visit, indicator_ge_zero]) hzA)
        have notSafe : ¬ (∀ w ∈ xs, w ∉ A) := fun h ↦ h z hz hzA
        simpa [eventIndicator, notSafe] using total
  dsimp only [mean] at union
  rw [localWalkMean_const (localLazyKernel_row G D), localWalkMean_add] at union
  simp_rw [localWalkMean_sum] at union
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  refine union.trans (add_le_add_left ?_ _)
  calc
    _ ≤ ∑ z ∈ A, ∑ t ∈ range (n + 1), if R ≤ t then envelope t else 0 := by
      apply sum_le_sum
      intro z _
      apply sum_le_sum
      intro t ht
      by_cases h : R ≤ t
      · simp only [if_pos h, visit]
        rw [localWalkMean_vertex_truncate (localLazyKernel_row G D)
          (Nat.le_of_lt_succ (mem_range.mp ht))]
        exact heat t u z
      · simp only [if_neg h, localWalkMean_const (localLazyKernel_row G D), le_refl]
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun _ _ ↦ truncated_envelope_sum_le nn summable R n

/-- Infinitely many reachable endpoints off the forbidden set yield a
uniform positive escape probability under a summable heat envelope. -/
theorem exists_pos_singleWalkAvoidMass_of_summable
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t) (summable : Summable envelope)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t)
    (A : Finset V) (u : V)
    (many : Set.Infinite {v | ∃ p : G.Walk u v, ∀ z ∈ p.support.tail, z ∉ A}) :
    ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D A u n := by
  have limit := (tendsto_sum_nat_add envelope).const_mul (A.card : ℝ)
  rw [mul_zero] at limit
  obtain ⟨R, hR⟩ := ((tendsto_order.mp limit).2 (1 / 2) (by norm_num)).exists
  have finite : (⋃ z ∈ A, rootedBall G z R).Finite :=
    A.finite_toSet.biUnion fun z _ ↦ finite_rootedBall G z R
  obtain ⟨v, ⟨p, avoid⟩, outside⟩ := many.exists_notMem_finite finite
  have far z (hz : z ∈ A) : (R : ENat) ≤ G.edist v z := by
    rw [G.edist_comm]
    exact le_of_lt (lt_of_not_ge (fun h ↦ outside (Set.mem_iUnion₂.mpr ⟨z, hz, h⟩)))
  refine ⟨(1 / (2 * (D : ℝ))) ^ p.length * (1 / 2), by positivity, ?_⟩
  apply singleWalkAvoidMass_of_prefix G dpos cap A p avoid (by norm_num) (by norm_num)
  intro n
  have hit := singleWalkHitMass_le_of_summable G dpos cap nn summable heat A v R n far
  linarith

open private returnCount returnCount_one from Erdos64.ExpanderWalkWindows
open private LateReturn from Erdos64.ExpanderEscapeArcs

/-- The probability of returning to a prescribed finite set after a temporal
cutoff is bounded by the unweighted envelope tail. -/
theorem lateReturnMean_le_of_summable
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t) (summable : Summable envelope)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t)
    (A : Finset V) (k n : ℕ) (u : V) :
    localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
      (fun xs ↦ eventIndicator (LateReturn A k xs)) ≤
      (A.card : ℝ) * ∑' t : ℕ, envelope (t+k+1) := by
  have valid a b (_ : b ∈ lazySuccessors G a) : True := trivial
  have union := localWalkMean_mono_on_traces (n := n) (u := u)
    (localLazyKernel_nonneg G dpos cap) valid
    (f := fun xs ↦ eventIndicator (LateReturn A k xs)) (g := returnCount A k (n + 1)) (by
      intro xs len _ _
      change eventIndicator (LateReturn A k xs) ≤ returnCount A k (n + 1) xs
      by_cases hit : LateReturn A k xs
      · rw [eventIndicator, if_pos hit]
        obtain ⟨t, z, late, visit, mem⟩ := hit
        exact returnCount_one late (len ▸ (List.getElem?_eq_some_iff.mp visit).1) visit mem
      · rw [eventIndicator, if_neg hit]
        exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_ge_zero _)
  refine union.trans ?_
  change localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
    (fun xs ↦ ∑ t ∈ range (n + 1), ∑ z ∈ A,
      eventIndicator (k < t ∧ xs[t]? = some z)) ≤ _
  simp_rw [localWalkMean_sum]
  calc
    _ ≤ ∑ t ∈ range (n + 1), ∑ _ ∈ A, if k < t then envelope t else 0 := by
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro z _
      by_cases late : k < t
      · simp only [late, true_and, if_true]
        rw [localWalkMean_vertex_truncate (localLazyKernel_row G D)
          (Nat.le_of_lt_succ (mem_range.mp ht))]
        exact heat t u z
      · simp [late, eventIndicator, localWalkMean_const (localLazyKernel_row G D)]
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (by
        have tail := truncated_envelope_sum_le nn summable (k+1) n
        simpa only [Nat.lt_iff_add_one_le, Nat.add_assoc] using tail)
        (by positivity)

/-- The three estimates used for escape arcs in a locally finite limit.
All bounds work for every finite horizon, with the cutoffs fixed first. -/
structure WalkTailControl {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (D : ℕ) : Prop where
  escape : ∀ (A : Finset V) (u : V),
    Set.Infinite {v | ∃ p : G.Walk u v, ∀ z ∈ p.support.tail, z ∉ A} →
    ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D A u n
  meeting : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n m u v,
    localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      (∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) < ε
  returnTail : ∀ (A : Finset V) (ε : ℝ), 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n u,
    localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
      (fun xs ↦ eventIndicator (LateReturn A k xs)) < ε

/-- The weighted summability assumption gives the late meeting bound and
also the unweighted summability needed for visits to a finite set. -/
theorem WalkTailControl.of_summable
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (conn : G.Connected) {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1) * envelope t))
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t) :
    WalkTailControl G D := by
  have one : Summable envelope := by
    apply Summable.of_nonneg_of_le nn _ summable
    intro t
    exact le_mul_of_one_le_left (nn t) (le_add_of_nonneg_left (Nat.cast_nonneg t))
  refine ⟨exists_pos_singleWalkAvoidMass_of_summable G dpos cap nn one heat,
    fun _ positive ↦ localTwoWalkMean_late_meeting_of_summable G conn dpos cap nn summable heat positive, ?_⟩
  intro A ε positive
  have limit : Tendsto (fun k : ℕ ↦ (A.card : ℝ) * ∑' j : ℕ, envelope (j+k+1)) atTop (𝓝 0) := by
    simpa only [Nat.add_assoc, mul_zero] using
      ((tendsto_sum_nat_add envelope).comp (tendsto_add_atTop_nat 1)).const_mul (A.card : ℝ)
  obtain ⟨K, bound⟩ := eventually_atTop.mp ((tendsto_order.mp limit).2 ε positive)
  exact ⟨K, fun k hk n u ↦ (lateReturnMean_le_of_summable G dpos cap nn one heat A k n u).trans_lt
    (bound k hk)⟩

/-- Geometric decay is summable after weighting by the number of time pairs. -/
theorem summable_weighted_geometric {ρ : ℝ} (nn : 0 ≤ ρ) (lt : ρ < 1) :
    Summable (fun t : ℕ ↦ ((t : ℝ)+1)*ρ^t) := by
  have hs : Summable (fun t : ℕ ↦ (t : ℝ)*ρ^t) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg nn])
  simpa only [add_mul, one_mul] using hs.add (summable_geometric_of_lt_one nn lt)

/-- Geometric heat bounds give the same escape estimates. -/
theorem WalkTailControl.of_geometric
    {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (conn : G.Connected) {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {ρ : ℝ} (nn : 0 ≤ ρ) (lt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    WalkTailControl G D := by
  exact WalkTailControl.of_summable G conn dpos cap (fun _ ↦ pow_nonneg nn _)
    (summable_weighted_geometric nn lt) heat


/-- The two outside walks may lose a local success through either a late return
or a late meeting. The additive pointwise error accrues once per time or time pair. -/
noncomputable def arcEnvelopeError (envelope : ℕ → ℝ) (error : ℝ) (A L k : ℕ) : ℝ :=
  2*(A : ℝ)*(((L : ℝ)+1)*error + ∑' j : ℕ, envelope (j+k+1)) +
  (((L : ℝ)+1)^2*error + ∑' j : ℕ, ((j+k+1 : ℕ)+1 : ℝ)*envelope (j+k+1))

theorem arcEnvelopeError_nonneg {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    {error : ℝ} (en : 0 ≤ error) (A L k : ℕ) :
    0 ≤ arcEnvelopeError envelope error A L k := by
  have first : 0 ≤ ∑' j : ℕ, envelope (j+k+1) := tsum_nonneg (fun _ ↦ nn _)
  have second : 0 ≤ ∑' j : ℕ, ((j+k+1 : ℕ)+1 : ℝ)*envelope (j+k+1) :=
    tsum_nonneg (fun _ ↦ mul_nonneg (by positivity) (nn _))
  unfold arcEnvelopeError
  positivity

theorem arcEnvelopeError_mono_region {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    {error : ℝ} (en : 0 ≤ error) {A B : ℕ} (card : A ≤ B) (L k : ℕ) :
    arcEnvelopeError envelope error A L k ≤ arcEnvelopeError envelope error B L k := by
  have first : 0 ≤ ∑' j : ℕ, envelope (j+k+1) := tsum_nonneg (fun _ ↦ nn _)
  unfold arcEnvelopeError
  gcongr

/-- Fix the time cutoff before choosing the sufficiently late finite graph. -/
theorem eventually_arcEnvelopeError_lt {envelope : ℕ → ℝ}
    (B : ℕ) {τ : ℝ} (τp : 0 < τ) {L n : ℕ → ℕ} {c : ℝ} (cn : 0 ≤ c)
    (small : Tendsto (fun i ↦ ((L i : ℝ)+1)^2/n i) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, arcEnvelopeError envelope (c/n i) B (L i) k < τ := by
  let weighted (t : ℕ) := ((t : ℝ)+1)*envelope t
  let tail (k : ℕ) := 2*(B : ℝ)*(∑' j : ℕ, envelope (j+k+1)) + ∑' j : ℕ, weighted (j+k+1)
  have one : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, envelope (j+k+1)) atTop (𝓝 0) := by
    simpa only [Nat.add_assoc] using (tendsto_sum_nat_add envelope).comp (tendsto_add_atTop_nat 1)
  have two : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, weighted (j+k+1)) atTop (𝓝 0) := by
    simpa only [Nat.add_assoc] using (tendsto_sum_nat_add weighted).comp (tendsto_add_atTop_nat 1)
  have tailLimit : Tendsto tail atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (one.const_mul (2*(B : ℝ))).add two
  have size := small.const_mul ((2*(B : ℝ)+1)*c)
  rw [mul_zero] at size
  filter_upwards [tailLimit.eventually_lt_const (half_pos τp)] with k hk
  filter_upwards [size.eventually_lt_const (half_pos τp)] with i hi
  have bound : (L i : ℝ)+1 ≤ ((L i : ℝ)+1)^2 := by nlinarith [sq_nonneg (L i : ℝ)]
  have use := mul_le_mul_of_nonneg_right bound (div_nonneg cn (Nat.cast_nonneg (n i)))
  have scaled := mul_le_mul_of_nonneg_left use (show 0 ≤ 2*(B : ℝ) by positivity)
  unfold arcEnvelopeError
  dsimp [tail, weighted] at hk
  rw [div_eq_mul_inv] at scaled hi ⊢
  linarith only [scaled, hk, hi]

open private returnCount meetCount window_indicator_bound walkMean_sum twoWalkMean_sum
  twoWalkMean_add twoWalkMean_mono walkMean_vertex_le twoWalkMean_meeting_le walkMean_const from
  Erdos64.ExpanderWalkWindows

theorem arc_window_mass_le_full_add_of_envelope {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (row : ∀ u, ∑ v, K u v = 1) (nonneg : ∀ u v, 0 ≤ K u v)
    (symm : K.IsSymm) {error : ℝ} (en : 0 ≤ error)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t))
    (heat : ∀ t u v, (K^t) u v ≤ error + envelope t)
    (A : Finset V) (k n m L : ℕ) (u v : V) (left : n ≤ L) (right : m ≤ L) :
    twoWalkMean K n m u v (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys)) ≤
      twoWalkMean K n m u v (fun xs ys ↦ eventIndicator (ArcSafe A xs ys)) +
        arcEnvelopeError envelope error A.card L k := by
  have one : Summable envelope := by
    apply Summable.of_nonneg_of_le nn _ summable
    intro t
    exact le_mul_of_one_le_left (nn t) (le_add_of_nonneg_left (Nat.cast_nonneg t))
  let tail₁ := ∑' j : ℕ, envelope (j+k+1)
  let tail₂ := ∑' j : ℕ, ((j+k+1 : ℕ)+1 : ℝ)*envelope (j+k+1)
  have returns (l : ℕ) (a : V) :
      walkMean K l a (returnCount A k (L+1)) ≤
        (A.card : ℝ)*(((L : ℝ)+1)*error + tail₁) := by
    unfold returnCount
    simp only [walkMean_sum]
    calc
      _ ≤ ∑ t ∈ range (L+1), ∑ z ∈ A, (error+ if k < t then envelope t else 0) := by
        apply sum_le_sum
        intro t _
        apply sum_le_sum
        intro z _
        by_cases late : k < t
        · simp only [late, true_and, if_true]
          exact (walkMean_vertex_le K row nonneg l t a z).trans (heat t a z)
        · simpa only [late, false_and, if_false, eventIndicator, walkMean_const K row, add_zero]
            using en
      _ = (A.card : ℝ)*(((L : ℝ)+1)*error +
            ∑ t ∈ range (L+1), if k<t then envelope t else 0) := by
        simp only [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,card_range,Nat.cast_add,Nat.cast_one]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (add_le_add_left _ _) (Nat.cast_nonneg _)
        have ht := truncated_envelope_sum_le nn one (k+1) L
        simpa only [tail₁,Nat.lt_iff_add_one_le,Nat.add_assoc] using ht
  have meetings :
      twoWalkMean K n m u v (meetCount k (L+1)) ≤ ((L : ℝ)+1)^2*error + tail₂ := by
    unfold meetCount
    simp only [twoWalkMean_sum]
    calc
      _ ≤ ∑ b ∈ range (L+1), ∑ c ∈ range (L+1),
          (error + if k < b ∨ k < c then envelope (b+c) else 0) := by
        apply sum_le_sum
        intro b _
        apply sum_le_sum
        intro c _
        by_cases late : k < b ∨ k < c
        · simp only [late, true_and, if_true]
          exact ((twoWalkMean_meeting_le K row nonneg n m b c u v).trans_eq
            (meeting_sum_eq_power K symm u v b c)).trans (heat (b+c) u v)
        · simpa [late,twoWalkMean,eventIndicator,walkMean_const K row] using en
      _ = ((L : ℝ)+1)^2*error +
          ∑ b ∈ range (L+1), ∑ c ∈ range (L+1), if k < b ∨ k < c then envelope (b+c) else 0 := by
        simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ _ := add_le_add_left (late_time_pairs_le_tail nn summable L L k) _
  have bound := twoWalkMean_mono K nonneg (n := n) (m := m) (u := u) (v := v)
    (fun xs ys hx hy ↦ window_indicator_bound A k (L+1) xs ys
      (hx ▸ Nat.add_le_add_right left 1) (hy ▸ Nat.add_le_add_right right 1))
  simp only [twoWalkMean_add] at bound
  have first : twoWalkMean K n m u v (fun xs _ ↦ returnCount A k (L+1) xs) =
      walkMean K n u (returnCount A k (L+1)) := by
    simp only [twoWalkMean,walkMean_const K row]
  have second : twoWalkMean K n m u v (fun _ ys ↦ returnCount A k (L+1) ys) =
      walkMean K m v (returnCount A k (L+1)) := by
    simp only [twoWalkMean,walkMean_const K row]
  rw [first,second] at bound
  have lu := returns n u
  have lv := returns m v
  change _ ≤ _ + (2*(A.card : ℝ)*(((L : ℝ)+1)*error+tail₁) +
    (((L : ℝ)+1)^2*error+tail₂))
  linarith

end Erdos64.ExpanderExactCycles
