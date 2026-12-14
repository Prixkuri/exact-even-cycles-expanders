import Erdos64.ExpanderShorePaths

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open private localWalkMean_mono_on_traces localWalkMean_const localLazyKernel_row
  localLazyKernel_nonneg from Erdos64.ExpanderEscapeArcs
open private localWalkMean_mul_right from Erdos64.ExpanderShorePaths

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

private theorem mean_nonneg {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (n : ℕ) (v : V) (f : List V → ℝ) (hf : ∀ xs, 0 ≤ f xs) :
    0 ≤ localWalkMean (lazySuccessors G) (localLazyKernel G D) n v f := by
  rw [← localWalkMean_const (localLazyKernel_row G D) n v 0]
  exact localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap)
    (fun _ _ _ ↦ True.intro) (fun xs _ _ _ ↦ hf xs)

/-- Keeping only the summands following a fixed path in the walk mean
costs one edge-transition factor per prescribed step. -/
private theorem prefix_mean_le {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {u v : V} (p : G.Walk u v) (n : ℕ) (f : List V → ℝ) (hf : ∀ xs, 0 ≤ f xs) :
    (1 / (2 * (D : ℝ))) ^ p.length *
      localWalkMean (lazySuccessors G) (localLazyKernel G D) n v
        (fun xs ↦ f (p.support.dropLast ++ xs)) ≤
      localWalkMean (lazySuccessors G) (localLazyKernel G D) (n + p.length) u f := by
  induction p generalizing f with
  | nil => simp
  | @cons u w v e p ih =>
    have lower := ih (fun xs ↦ f (u :: xs)) (fun xs ↦ hf _)
    have step := single_le_sum (f := fun z ↦ localLazyKernel G D u z *
      localWalkMean (lazySuccessors G) (localLazyKernel G D) (n + p.length) z
        (fun xs ↦ f (u :: xs))) (fun z _ ↦ mul_nonneg
          (localLazyKernel_nonneg G dpos cap u z) (mean_nonneg G dpos cap _ _ _ (fun _ ↦ hf _)))
      (show w ∈ lazySuccessors G u by simp [lazySuccessors, e])
    have weight : localLazyKernel G D u w = 1 / (2 * D) := by
      simp [localLazyKernel, e, e.ne]
    dsimp only at step
    rw [weight] at step
    have drop : (Walk.cons e p).support.dropLast = u :: p.support.dropLast := by
      cases p <;> rfl
    simpa only [Walk.length_cons, pow_succ', mul_assoc, drop, List.cons_append, Nat.add_assoc,
      Nat.add_one, Nat.add_succ, localWalkMean] using
      (mul_le_mul_of_nonneg_left lower (by positivity : (0 : ℝ) ≤ 1 / (2 * D))).trans step

/-- Independent walks follow two prescribed prefixes. Their lengths and
the two remaining horizons may all differ. -/
theorem two_prefix_mean_le {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {x y u v : V} (p : G.Walk x u) (q : G.Walk y v) (n m : ℕ)
    (f : List V → List V → ℝ) (hf : ∀ xs ys, 0 ≤ f xs ys) :
    (1 / (2 * (D : ℝ))) ^ (p.length + q.length) *
      localTwoWalkMean G D n m u v
        (fun xs ys ↦ f (p.support.dropLast ++ xs) (q.support.dropLast ++ ys)) ≤
      localTwoWalkMean G D (n + p.length) (m + q.length) x y f := by
  let M := localWalkMean (lazySuccessors G) (localLazyKernel G D)
  let c : ℝ := 1 / (2 * D)
  let h xs := M m v (fun ys ↦ f (p.support.dropLast ++ xs) (q.support.dropLast ++ ys))
  have inner : M n u (fun xs ↦ h xs * c ^ q.length) ≤ M n u
      (fun xs ↦ M (m + q.length) y (f (p.support.dropLast ++ xs))) := by
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) (fun _ _ _ ↦ True.intro)
    intro xs _ _ _
    rw [mul_comm]
    exact prefix_mean_le G dpos cap q m _ (hf _)
  change localWalkMean _ _ n u _ ≤ _ at inner
  rw [localWalkMean_mul_right] at inner
  have outer := prefix_mean_le G dpos cap p n (fun xs ↦ M (m + q.length) y (f xs))
    (fun xs ↦ mean_nonneg G dpos cap _ _ _ (hf xs))
  change c ^ (p.length + q.length) * M n u h ≤ _
  rw [pow_add, mul_assoc, mul_comm (c ^ q.length)]
  exact (mul_le_mul_of_nonneg_left inner (pow_nonneg (by dsimp [c]; positivity) _)).trans outer

open private getElem?_of_mem_tail from Erdos64.ExpanderWalkWindows

private theorem arcSafe_iff_members (A : Finset V) (xs ys : List V) :
    ArcSafe A xs ys ↔ (∀ z ∈ xs.tail, z ∉ A) ∧ (∀ z ∈ ys.tail, z ∉ A) ∧
      ∀ z ∈ xs, z ∉ ys := by
  have avoid (ws : List V) :
      (∀ t z, 0 < t → ws[t]? = some z → z ∉ A) ↔ (∀ z ∈ ws.tail, z ∉ A) := by
    constructor
    · intro h z hz
      obtain ⟨t, pos, hit⟩ := getElem?_of_mem_tail hz
      exact h t z pos hit
    · intro h t z pos hit
      cases ws with
      | nil => simp at hit
      | cons w ws =>
        cases t with
        | zero => omega
        | succ t => exact h z (List.mem_of_getElem? (by simpa using hit : ws[t]? = some z))
  unfold ArcSafe
  rw [avoid, avoid]
  constructor
  · rintro ⟨hl, hr, dis⟩
    refine ⟨hl, hr, fun z hx hy ↦ ?_⟩
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hy
    exact dis s t z hs ht
  · rintro ⟨hl, hr, dis⟩
    exact ⟨hl, hr, fun _ _ z h₁ h₂ ↦ dis z (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₂)⟩

omit [∀ u, Fintype (G.neighborSet u)] in
private theorem arcSafe_prepend_paths [DecidableEq V] (A : Finset V)
    {x y u v : V} (p : G.Walk x u) (q : G.Walk y v)
    (left : ∀ z ∈ p.support.tail, z ∉ A) (right : ∀ z ∈ q.support.tail, z ∉ A)
    (dis : Disjoint p.support.toFinset q.support.toFinset) {xs ys : List V}
    (hx : xs.head? = some u) (hy : ys.head? = some v)
    (safe : ArcSafe (A ∪ p.support.toFinset ∪ q.support.toFinset) xs ys) :
    ArcSafe A (p.support.dropLast ++ xs) (q.support.dropLast ++ ys) := by
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    cases ys with
    | nil => simp at hy
    | cons b ys =>
      obtain rfl : a = u := Option.some.inj hx
      obtain rfl : b = v := Option.some.inj hy
      obtain ⟨lx, ly, sep⟩ := (arcSafe_iff_members _ _ _).mp safe
      have join {i j : V} (w : G.Walk i j) (zs : List V) :
          w.support.dropLast ++ j :: zs = w.support ++ zs := by
        conv_rhs => rw [w.support_eq_concat]
        simp
      have tail {i j : V} (w : G.Walk i j) (zs : List V) :
          (w.support ++ zs).tail = w.support.tail ++ zs := by cases w <;> rfl
      rw [join, join, arcSafe_iff_members, tail, tail]
      simp only [List.tail_cons, Finset.mem_union, List.mem_toFinset, not_or] at lx ly
      refine ⟨fun z hz ↦ (List.mem_append.mp hz).elim (left z) (fun h ↦ (lx z h).1.1),
        fun z hz ↦ (List.mem_append.mp hz).elim (right z) (fun h ↦ (ly z h).1.1), ?_⟩
      intro z hx hy
      rcases List.mem_append.mp hx with hp | hs <;> rcases List.mem_append.mp hy with hq | ht
      · exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)
      · exact (ly z ht).1.2 hp
      · exact (lx z hs).2 hq
      · exact sep z (List.mem_cons_of_mem _ hs) (List.mem_cons_of_mem _ ht)

/-- Follow the two exterior arms, then use simultaneous escape at their
tips with the entire gadget and both arm supports forbidden. This
transports the uniform lower bound to the original roots. -/
theorem simultaneousEscape_prepend_paths [DecidableEq V] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ z, G.degree z ≤ D) (A : Finset V) {x y u v : V}
    (p : G.Walk x u) (q : G.Walk y v) (left : ∀ z ∈ p.support.tail, z ∉ A)
    (right : ∀ z ∈ q.support.tail, z ∉ A) (dis : Disjoint p.support.toFinset q.support.toFinset)
    (tips : SimultaneousEscape G D (A ∪ p.support.toFinset ∪ q.support.toFinset) u v) :
    SimultaneousEscape G D A x y := by
  classical
  let B := A ∪ p.support.toFinset ∪ q.support.toFinset
  let c : ℝ := (1 / (2 * (D : ℝ))) ^ (p.length + q.length)
  obtain ⟨ε, pos, lower⟩ := tips
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨c * ε, mul_pos cp pos, fun k ↦ ?_⟩
  let f (xs ys : List V) := eventIndicator (ArcWindowSafe A k xs ys)
  have valid (a b : V) (_ : b ∈ lazySuccessors G a) : True := trivial
  have transfer : escapeMass G D B u v k ≤ localTwoWalkMean G D k k u v
      (fun xs ys ↦ f (p.support.dropLast ++ xs) (q.support.dropLast ++ ys)) := by
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    intro xs _ hx _
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    intro ys _ hy _
    by_cases safe : ArcSafe B xs ys
    · have full := arcSafe_prepend_paths G A p q left right dis hx hy safe
      have window : ArcWindowSafe A k (p.support.dropLast ++ xs) (q.support.dropLast ++ ys) :=
        ⟨fun t z pos _ ↦ full.1 t z pos, fun t z pos _ ↦ full.2.1 t z pos,
          fun s t z _ _ ↦ full.2.2 s t z⟩
      exact (show eventIndicator (ArcSafe B xs ys) = 1 from if_pos safe).le.trans
        (show 1 = f _ _ from (if_pos window).symm).le
    · simpa only [eventIndicator, if_neg safe] using
        (show 0 ≤ f _ _ from by dsimp [f, eventIndicator]; split <;> norm_num)
  have bound := (mul_le_mul_of_nonneg_left ((lower k).trans transfer) cp.le).trans
    (two_prefix_mean_le G dpos cap p q k k f (fun _ _ ↦ by
      dsimp [f, eventIndicator]; split <;> norm_num))
  exact bound.trans_eq (localArcWindowMean_eq_escapeMass G dpos cap A x y
    (Nat.le_add_right k p.length) (Nat.le_add_right k q.length))

open private edist_le_of_lazyTrace from Erdos64.ExpanderEscapeArcs

/-- Once individual escape probabilities are bounded below, sufficiently
separated tips escape simultaneously. The required separation is chosen
before the forbidden set and the tips. -/
theorem simultaneousEscape_of_separated_tips (conn : G.Connected) {D : ℕ}
    (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    {ε η : ℝ} (ep : 0 < ε) (hp : 0 < η) :
    ∃ R : ℕ, ∀ (A : Finset V) (u v : V), (R : ENat) < G.edist u v →
      (∀ n, ε ≤ singleWalkAvoidMass G D A u n) →
      (∀ n, η ≤ singleWalkAvoidMass G D A v n) → SimultaneousEscape G D A u v := by
  obtain ⟨k, bound⟩ := uniform_pair_avoidance_cutoff conn dpos cap hn hlt heat ep hp
  refine ⟨k + k, fun A u v far left right ↦ ⟨ε * η / 2, by positivity, fun n ↦ ?_⟩⟩
  apply (bound A u v left right n n).trans
  have valid a b (hb : b ∈ lazySuccessors G a) : a = b ∨ G.Adj a b := by
    simpa [lazySuccessors, eq_comm] using hb
  apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
  intro xs _ hx cx
  apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
  intro ys _ hy cy
  dsimp only
  unfold eventIndicator
  split
  · rename_i h
    obtain ⟨lx, ly, late⟩ := h
    have sep : ∀ z ∈ xs, z ∉ ys := by
      intro z hz hz'
      obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hz
      obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hz'
      have early : ¬ (k < s ∨ k < t) := fun h ↦ late ⟨s, t, z, h, hs, ht⟩
      have l := edist_le_of_lazyTrace hx cx hs
      have r := edist_le_of_lazyTrace hy cy ht
      have reach := (G.edist_triangle (u := u) (v := z) (w := v)).trans
        (add_le_add l ((show G.edist z v = G.edist v z from G.edist_comm).le.trans r))
      apply (not_le_of_gt far) (reach.trans ?_)
      exact_mod_cast (show s + t ≤ k + k by omega)
    rw [if_pos ((arcSafe_iff_members A xs ys).mpr ⟨lx, ly, sep⟩)]
  · split <;> norm_num

end Erdos64.ExpanderExactCycles
