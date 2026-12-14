import Erdos64.ExpanderEscapePrefixes

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open private edist_le_of_lazyTrace finite_rootedBall localWalkMean_mono_on_traces
  localLazyKernel_nonneg localWalkMean_const localWalkMean_add localLazyKernel_row from Erdos64.ExpanderEscapeArcs
open private localWalkMean_mul_right from Erdos64.ExpanderShorePaths
open private mean_nonneg from Erdos64.ExpanderEscapePrefixes

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

/-- Expectation of a function of independent finite traces, one for each
listed starting vertex (repetitions specify separate independent samples). -/
noncomputable def sampleMean (D n : ℕ) : List V → (List (List V) → ℝ) → ℝ
  | [], f => f []
  | r :: rs, f => localWalkMean (lazySuccessors G) (localLazyKernel G D) n r
      (fun xs ↦ sampleMean D n rs (fun xss ↦ f (xs :: xss)))

private theorem sampleMean_mono {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (n : ℕ) (rs : List V) (f g : List (List V) → ℝ) (le : ∀ xss, f xss ≤ g xss) :
    sampleMean G D n rs f ≤ sampleMean G D n rs g := by
  induction rs generalizing f g with
  | nil => exact le []
  | cons r rs ih =>
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) (fun _ _ _ ↦ True.intro)
    exact fun xs _ _ _ ↦ ih _ _ (fun xss ↦ le (xs :: xss))

private theorem sampleMean_zero (D n : ℕ) (rs : List V) :
    sampleMean G D n rs (fun _ ↦ 0) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sampleMean, ih, localWalkMean_const (localLazyKernel_row G D)]

/-- Every trace avoids the forbidden set at positive times. All vertices
that hit every trace lie among the still-unprotected vertices of K. -/
private def SampleCover (A K : Finset V) (xss : List (List V)) : Prop :=
  (∀ xs ∈ xss, ∀ z ∈ xs.tail, z ∉ A) ∧ (∀ z, (∀ xs ∈ xss, z ∈ xs) → z ∈ K)

private theorem IsTwoVertexShore.initial_sample_cover_of_tail_control [DecidableEq V]
    {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D) :
    ∃ K : Finset V, ∃ δ > 0, ∀ n,
      δ ≤ sampleMean G D n [x,y] (fun xss ↦ eventIndicator
        (SampleCover (insert x (insert y B)) K xss)) := by
  classical
  obtain ⟨k, δ, pos, good⟩ := shore.both_roots_early_intersections_of_tail_control noShore dpos cap control
  let K := (finite_rootedBall G x k).toFinset
  refine ⟨K, δ, pos, fun n ↦ (good n n).trans ?_⟩
  have valid a b (h : b ∈ lazySuccessors G a) : a = b ∨ G.Adj a b := by
    simpa [lazySuccessors, eq_comm] using h
  apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
  intro xs _ head chain
  apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
  intro ys _ _ _
  change eventIndicator _ ≤ eventIndicator (SampleCover _ K [xs,ys])
  unfold eventIndicator
  split
  · rename_i h
    obtain ⟨left, right, early⟩ := h
    apply le_of_eq
    symm
    apply if_pos
    refine ⟨by simpa using And.intro left right, fun z visits ↦ ?_⟩
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp (visits xs (by simp))
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp (visits ys (by simp))
    have bound : s ≤ k := le_of_not_gt fun h ↦ early ⟨s,t,z,Or.inl h,hs,ht⟩
    have inside : z ∈ rootedBall G x k :=
      (edist_le_of_lazyTrace head chain hs).trans (by exact_mod_cast bound)
    simpa [K] using inside
  · split <;> norm_num


/-- A fixed finite list of independent samples from the two prescribed
roots has a uniformly positive probability of avoiding the shore at
positive times and defeating every singleton cut. The list of roots and
the bound are chosen before the horizon. -/
theorem IsTwoVertexShore.finite_samples_no_single_cut_of_tail_control [DecidableEq V]
    {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D) :
    ∃ rs : List V, (∀ r ∈ rs, r = x ∨ r = y) ∧ ∃ δ > 0, ∀ n,
      δ ≤ sampleMean G D n rs (fun xss ↦ eventIndicator
        ((∀ xs ∈ xss, ∀ z ∈ xs.tail, z ∉ insert x (insert y B)) ∧
         ∀ z, ∃ xs ∈ xss, z ∉ xs)) := by
  classical
  let A := insert x (insert y B)
  obtain ⟨K, base, pos, init⟩ := shore.initial_sample_cover_of_tail_control G noShore dpos cap control
  have extend (T : Finset V) : ∃ rs : List V, (∀ r ∈ rs, r = x ∨ r = y) ∧ ∃ δ > 0, ∀ n,
      δ ≤ sampleMean G D n rs (fun xss ↦ eventIndicator (SampleCover A (K \ T) xss)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[x,y], by simp, base, pos, by simpa [A] using init⟩
    | @insert a T _ ih =>
      obtain ⟨rs, roots, δ, pd, bound⟩ := ih
      obtain ⟨r, root, off, ε, pe, avoid⟩ := shore.external_single_escape_of_tail_control noShore {a}
        (by simp) control
      let C := insert x (insert y (B ∪ {a}))
      refine ⟨r :: rs, by simpa using And.intro root roots, ε * δ, mul_pos pe pd, fun n ↦ ?_⟩
      have lower := mul_le_mul_of_nonneg_right (avoid n) pd.le
      change ε * δ ≤ singleWalkAvoidMass G D C r n * δ at lower
      unfold singleWalkAvoidMass at lower
      rw [← localWalkMean_mul_right] at lower
      apply lower.trans
      apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) (fun _ _ _ ↦ True.intro)
      intro xs _ head _
      change eventIndicator (∀ z ∈ xs.tail, z ∉ C) * δ ≤
        sampleMean G D n rs (fun xss ↦ eventIndicator (SampleCover A (K \ insert a T) (xs :: xss)))
      by_cases safe : ∀ z ∈ xs.tail, z ∉ C
      · rw [show eventIndicator _ = 1 from if_pos safe, one_mul]
        have misses : a ∉ xs := by
          cases xs with
          | nil => simp
          | cons b l =>
            obtain rfl : b = r := Option.some.inj head
            have ra : b ≠ a := by simpa using off
            simp only [List.mem_cons, not_or]
            exact ⟨ra.symm, fun ha ↦ safe a ha (by simp [C])⟩
        apply (bound n).trans
        apply sampleMean_mono G dpos cap
        intro xss
        unfold eventIndicator
        split
        · rename_i old
          apply le_of_eq
          symm
          apply if_pos
          refine ⟨?_, fun z all ↦ ?_⟩
          · intro ws hw z hz
            rcases List.mem_cons.mp hw with rfl | h
            · have hc := safe z hz
              simp only [C, A, Finset.mem_insert, Finset.mem_union] at *
              tauto
            · exact old.1 ws h z hz
          · have prev := Finset.mem_sdiff.mp (old.2 z (fun ws hw ↦ all ws (List.mem_cons_of_mem _ hw)))
            have ne : z ≠ a := fun eq ↦ misses (eq ▸ all xs (by simp))
            exact Finset.mem_sdiff.mpr ⟨prev.1, by simp [ne, prev.2]⟩
        · split <;> norm_num
      · rw [show eventIndicator _ = 0 from if_neg safe, zero_mul, ← sampleMean_zero G D n rs]
        apply sampleMean_mono G dpos cap
        intro xss
        dsimp [eventIndicator]
        split <;> norm_num
  obtain ⟨rs, roots, δ, pd, bound⟩ := extend K
  refine ⟨rs, roots, δ, pd, fun n ↦ ?_⟩
  apply (bound n).trans
  apply sampleMean_mono G dpos cap
  intro xss
  simp [SampleCover, A]

theorem IsTwoVertexShore.finite_samples_no_single_cut [DecidableEq V]
    {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ rs : List V, (∀ r ∈ rs, r = x ∨ r = y) ∧ ∃ δ > 0, ∀ n,
      δ ≤ sampleMean G D n rs (fun xss ↦ eventIndicator
        ((∀ xs ∈ xss, ∀ z ∈ xs.tail, z ∉ insert x (insert y B)) ∧
         ∀ z, ∃ xs ∈ xss, z ∉ xs)) :=
  shore.finite_samples_no_single_cut_of_tail_control G noShore dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat)

private theorem sampleMean_const (D n : ℕ) (rs : List V) (c : ℝ) :
    sampleMean G D n rs (fun _ ↦ c) = c := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sampleMean, ih, localWalkMean_const (localLazyKernel_row G D)]

private theorem sampleMean_add (D n : ℕ) (rs : List V) (f g : List (List V) → ℝ) :
    sampleMean G D n rs (fun xss ↦ f xss + g xss) =
      sampleMean G D n rs f + sampleMean G D n rs g := by
  induction rs generalizing f g with
  | nil => rfl
  | cons r rs ih => simp only [sampleMean, ih, localWalkMean_add]

private def pairCost {α : Type*} (f : α → α → ℝ) : List α → ℝ
  | [] => 0
  | a :: as => (as.map (f a)).sum + pairCost f as

private theorem mean_list_sum (D n : ℕ) (u : V) {α : Type*} (as : List α)
    (f : α → List V → ℝ) :
    localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
      (fun xs ↦ (as.map (fun a ↦ f a xs)).sum) =
      (as.map (fun a ↦ localWalkMean (lazySuccessors G) (localLazyKernel G D) n u (f a))).sum := by
  induction as with
  | nil => simp [localWalkMean_const (localLazyKernel_row G D)]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, localWalkMean_add, ih]

private theorem sampleMean_list_sum (D n : ℕ) (rs : List V) (f : List V → ℝ) :
    sampleMean G D n rs (fun xss ↦ (xss.map f).sum) =
      (rs.map (fun r ↦ localWalkMean (lazySuccessors G) (localLazyKernel G D) n r f)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [sampleMean, List.map_cons, List.sum_cons, sampleMean_add,
      sampleMean_const, ih, localWalkMean_add, localWalkMean_const (localLazyKernel_row G D)]

private theorem sampleMean_pairCost (D n : ℕ) (rs : List V) (f : List V → List V → ℝ) :
    sampleMean G D n rs (pairCost f) =
      pairCost (fun u v ↦ localTwoWalkMean G D n n u v f) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [sampleMean, pairCost, sampleMean_add, sampleMean_list_sum, localWalkMean_add,
      ih, localWalkMean_const (localLazyKernel_row G D), mean_list_sum, localTwoWalkMean]

private theorem pairCost_le {α : Type*} (rs : List α) (f : α → α → ℝ) {e : ℝ}
    (he : 0 ≤ e) (bound : ∀ u v, f u v ≤ e) :
    pairCost f rs ≤ (rs.length : ℝ)^2 * e := by
  induction rs with
  | nil => simp [pairCost]
  | cons r rs ih =>
    have row (as : List α) : (as.map (f r)).sum ≤ (as.length : ℝ) * e := by
      induction as with
      | nil => simp
      | cons a as h =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [bound r a]
    simp only [pairCost, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [row rs, mul_nonneg (Nat.cast_nonneg (α := ℝ) rs.length) he]

private def LateMeet (k : ℕ) (xs ys : List V) :=
  ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z

private theorem indicator_exists_mem_le_sum {α : Type*} (l : List α) (P : α → Prop) :
    eventIndicator (∃ a ∈ l, P a) ≤ (l.map (fun a ↦ eventIndicator (P a))).sum := by
  induction l with
  | nil => simp [eventIndicator]
  | cons a l ih =>
    by_cases h : P a <;> by_cases any : ∃ b ∈ l, P b <;>
      simp [eventIndicator, h, any] at ih ⊢ <;> linarith

private theorem badPair_le_cost (k : ℕ) (xss : List (List V)) :
    eventIndicator (¬ xss.Pairwise (fun xs ys ↦ ¬ LateMeet k xs ys)) ≤
      pairCost (fun xs ys ↦ eventIndicator (LateMeet k xs ys)) xss := by
  classical
  induction xss with
  | nil => simp [eventIndicator, pairCost]
  | cons xs xss ih =>
    let f := fun ys ↦ eventIndicator (LateMeet k xs ys)
    have addBound : eventIndicator (∃ ys ∈ xss, LateMeet k xs ys) ≤ (xss.map f).sum := by
      exact indicator_exists_mem_le_sum xss _
    change _ ≤ (xss.map f).sum + _
    apply le_trans _ (add_le_add addBound ih)
    have eq : (∃ ys ∈ xss, LateMeet k xs ys) ↔ ¬ ∀ ys ∈ xss, ¬ LateMeet k xs ys := by simp
    by_cases all : ∀ ys ∈ xss, ¬ LateMeet k xs ys <;>
      by_cases pairs : xss.Pairwise (fun a b ↦ ¬ LateMeet k a b) <;>
      simp only [eventIndicator, List.pairwise_cons, eq, all, pairs] <;> norm_num <;>
        split <;> norm_num

/-- In the same samples that avoid every singleton cut, all pairwise
intersections occur before a common time cutoff. Both the cutoff and the
positive lower bound are uniform in the common finite horizon. -/
theorem IsTwoVertexShore.finite_samples_early_intersections_of_tail_control [DecidableEq V]
    {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D) :
    ∃ rs : List V, (∀ r ∈ rs, r = x ∨ r = y) ∧ ∃ k : ℕ, ∃ γ > 0, ∀ n,
      γ ≤ sampleMean G D n rs (fun xss ↦ eventIndicator
        (((∀ xs ∈ xss, ∀ z ∈ xs.tail, z ∉ insert x (insert y B)) ∧
          ∀ z, ∃ xs ∈ xss, z ∉ xs) ∧
         xss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
           xs[s]? = some z ∧ ys[t]? = some z))) := by
  classical
  obtain ⟨rs, roots, δ, pos, cover⟩ :=
    shore.finite_samples_no_single_cut_of_tail_control G noShore dpos cap control
  let N := (rs.length : ℝ)^2
  let ε := δ / (2 * (N + 1))
  have hN : 0 ≤ N := sq_nonneg _
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨k, tail⟩ := control.meeting ε he
  refine ⟨rs, roots, k, δ / 2, by positivity, fun n ↦ ?_⟩
  let C (xss : List (List V)) := (∀ xs ∈ xss, ∀ z ∈ xs.tail, z ∉ insert x (insert y B)) ∧
    ∀ z, ∃ xs ∈ xss, z ∉ xs
  let E (xss : List (List V)) := xss.Pairwise (fun xs ys ↦ ¬ LateMeet k xs ys)
  let M := sampleMean G D n rs
  have split : M (fun ss ↦ eventIndicator (C ss)) ≤
      M (fun ss ↦ eventIndicator (C ss ∧ E ss)) + M (fun ss ↦ eventIndicator (¬ E ss)) := by
    rw [← sampleMean_add]
    apply sampleMean_mono G dpos cap
    intro ss
    by_cases c : C ss <;> by_cases e : E ss <;> simp [eventIndicator, c, e]
  have bad : M (fun ss ↦ eventIndicator (¬ E ss)) ≤ N * ε := by
    apply (sampleMean_mono G dpos cap n rs _ _ (badPair_le_cost k)).trans
    rw [sampleMean_pairCost]
    exact pairCost_le rs _ he.le (fun u v ↦ (tail k le_rfl n n u v).le)
  have scale : ε * (2 * (N + 1)) = δ := by
    exact div_mul_cancel₀ _ (by positivity : 2 * (N + 1) ≠ 0)
  have lower : δ ≤ M (fun ss ↦ eventIndicator (C ss)) := cover n
  change δ / 2 ≤ M (fun ss ↦ eventIndicator (C ss ∧ E ss))
  nlinarith

theorem IsTwoVertexShore.finite_samples_early_intersections [DecidableEq V]
    {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ rs : List V, (∀ r ∈ rs, r = x ∨ r = y) ∧ ∃ k : ℕ, ∃ γ > 0, ∀ n,
      γ ≤ sampleMean G D n rs (fun xss ↦ eventIndicator
        (((∀ xs ∈ xss, ∀ z ∈ xs.tail, z ∉ insert x (insert y B)) ∧
          ∀ z, ∃ xs ∈ xss, z ∉ xs) ∧
         xss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
           xs[s]? = some z ∧ ys[t]? = some z))) :=
  shore.finite_samples_early_intersections_of_tail_control G noShore dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat)

open private LateReturn lateReturnMean_le from Erdos64.ExpanderEscapeArcs

/-- An event of uniformly positive mass for a fixed finite sample family
can also require every trace to stay out of a prescribed finite set after
a fixed time. The cutoff is chosen before the horizon. -/
theorem sampleMean_avoid_finite_after_of_tail_bound {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D)
    (rs : List V) (E : ℕ → List (List V) → Prop) {δ : ℝ} (pd : 0 < δ)
    (good : ∀ n, δ ≤ sampleMean G D n rs (fun ss ↦ eventIndicator (E n ss)))
    (F : Finset V)
    (returnBound : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ n u,
      localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
        (fun xs ↦ eventIndicator (LateReturn F L xs)) < ε) :
    ∃ L : ℕ, ∀ n, δ / 2 ≤ sampleMean G D n rs (fun ss ↦ eventIndicator
      (E n ss ∧ ∀ xs ∈ ss, ∀ t z, L < t → xs[t]? = some z → z ∉ F)) := by
  classical
  let cost := δ / (2 * ((rs.length : ℝ) + 1))
  have cp : 0 < cost := by dsimp [cost]; positivity
  obtain ⟨L, small⟩ := returnBound cost cp
  refine ⟨L, fun n ↦ ?_⟩
  let hit := LateReturn F L
  have sumBound (as : List V) :
      (as.map (fun r ↦ localWalkMean (lazySuccessors G) (localLazyKernel G D) n r
        (fun xs ↦ eventIndicator (hit xs)))).sum ≤ (as.length : ℝ) * cost := by
    induction as with
    | nil => simp
    | cons r as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul]
      exact (add_le_add (small n r).le ih).trans_eq (add_comm ..)
  let M := sampleMean G D n rs
  have bad : M (fun ss ↦ eventIndicator (∃ xs ∈ ss, hit xs)) < δ / 2 := by
    apply lt_of_le_of_lt (sampleMean_mono G dpos cap n rs _ _
      (fun ss ↦ indicator_exists_mem_le_sum ss hit)) ?_
    rw [sampleMean_list_sum]
    apply (sumBound rs).trans_lt
    dsimp [cost]
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    nlinarith
  let safe (ss : List (List V)) := ∀ xs ∈ ss, ∀ t z, L < t → xs[t]? = some z → z ∉ F
  have split : M (fun ss ↦ eventIndicator (E n ss)) ≤
      M (fun ss ↦ eventIndicator (E n ss ∧ safe ss)) + M (fun ss ↦ eventIndicator (∃ xs ∈ ss, hit xs)) := by
    rw [← sampleMean_add]
    apply sampleMean_mono G dpos cap
    intro ss
    have eq : (∃ xs ∈ ss, hit xs) ↔ ¬ safe ss := by simp [hit, LateReturn, safe]
    by_cases e : E n ss <;> by_cases s : safe ss <;> simp [eventIndicator, eq, e, s]
  have lower := (good n).trans split
  change δ / 2 ≤ M (fun ss ↦ eventIndicator (E n ss ∧ safe ss))
  linarith

theorem sampleMean_avoid_finite_after {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (rs : List V) (E : ℕ → List (List V) → Prop) {δ : ℝ} (pd : 0 < δ)
    (good : ∀ n, δ ≤ sampleMean G D n rs (fun ss ↦ eventIndicator (E n ss)))
    (F : Finset V) :
    ∃ L : ℕ, ∀ n, δ / 2 ≤ sampleMean G D n rs (fun ss ↦ eventIndicator
      (E n ss ∧ ∀ xs ∈ ss, ∀ t z, L < t → xs[t]? = some z → z ∉ F)) := by
  apply sampleMean_avoid_finite_after_of_tail_bound G dpos cap rs E pd good F
  intro ε pos
  have limit := ((((tendsto_pow_atTop_nhds_zero_of_lt_one hn hlt).mul_const ρ).div_const
    (1 - ρ)).const_mul (F.card : ℝ))
  simp only [zero_mul, zero_div, mul_zero] at limit
  obtain ⟨L, small⟩ := ((tendsto_order.mp limit).2 ε pos).exists
  exact ⟨L, fun n u ↦ (lateReturnMean_le G dpos cap hn hlt heat F L n u).trans_lt
    (by simpa only [pow_succ] using small)⟩

end Erdos64.ExpanderExactCycles
