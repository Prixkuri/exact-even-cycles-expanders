import Erdos64.ExpanderMixing

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped BigOperators Classical

/-- The real-valued indicator of an event. -/
noncomputable def eventIndicator (p : Prop) : ℝ := if p then 1 else 0

local notation "𝟙ₑ" => eventIndicator

section FiniteWalk

variable {V : Type*} [Fintype V] (K : Matrix V V ℝ)

/-- Finite Markov expectation for an `n`-step walk starting at `u`.
The samples are vertex lists, including the starting vertex at time zero. -/
noncomputable def walkMean : ℕ → V → (List V → ℝ) → ℝ
  | 0, u, f => f [u]
  | n+1, u, f => ∑ v, K u v * walkMean n v (fun xs ↦ f (u :: xs))

/-- The product of the transition weights of a particular vertex list. -/
noncomputable def walkWeight : List V → ℝ
  | u :: v :: xs => K u v * walkWeight (v :: xs)
  | _ => 1

omit [Fintype V] in
private theorem walkWeight_splice (p q : List V) (v : V) :
    walkWeight K (p ++ v :: q) = walkWeight K (p ++ [v]) * walkWeight K (v :: q) := by
  induction p with
  | nil => simp [walkWeight]
  | cons u p ih =>
    cases p with
    | nil => simp [walkWeight]
    | cons w p =>
      change K u w * walkWeight K ((w :: p) ++ v :: q) =
        (K u w * walkWeight K ((w :: p) ++ [v])) * walkWeight K (v :: q)
      rw [ih, mul_assoc]

omit [Fintype V] in
private theorem walkWeight_reverse (symm : K.IsSymm) (xs : List V) :
    walkWeight K xs.reverse = walkWeight K xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    cases xs with
    | nil => rfl
    | cons v xs =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change walkWeight K (xs.reverse ++ v :: [u]) = K u v * walkWeight K (v :: xs)
      rw [walkWeight_splice, ← List.reverse_cons, ih]
      change walkWeight K (v :: xs) * (K v u * 1) = _
      rw [mul_one, symm.apply u v, mul_comm]

/-- `walkMean` is the sum over all lists of the prescribed length with their
individual Markov weights. -/
theorem walkMean_eq_sum_weight (n : ℕ) (u : V) (f : List V → ℝ) :
    walkMean K n u f =
      ∑ tail : Fin n → V, walkWeight K (u :: List.ofFn tail) * f (u :: List.ofFn tail) := by
  classical
  induction n generalizing u f with
  | zero =>
    simp [walkMean, walkWeight]
  | succ n ih =>
    simp only [walkMean, ih, mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ V)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro tail _
    simp [Fin.consEquiv, List.ofFn_succ, walkWeight, mul_assoc]

private theorem walkMean_const (row : ∀ u, ∑ v, K u v = 1) (n : ℕ) (u : V) (a : ℝ) :
    walkMean K n u (fun _ ↦ a) = a := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [walkMean, ih, ← sum_mul, row, one_mul]

private theorem walkMean_add (n : ℕ) (u : V) (f g : List V → ℝ) :
    walkMean K n u (fun xs ↦ f xs + g xs) = walkMean K n u f + walkMean K n u g := by
  induction n generalizing u f g with
  | zero => rfl
  | succ n ih => simp only [walkMean, ih, mul_add, sum_add_distrib]

private theorem walkMean_scale (n : ℕ) (u : V) (a : ℝ) (f : List V → ℝ) :
    walkMean K n u (fun xs ↦ a * f xs) = a * walkMean K n u f := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    simp only [walkMean, ih, mul_sum]
    exact sum_congr rfl (fun _ _ ↦ by ring)

private theorem walkMean_sum {ι : Type*} (n : ℕ) (u : V) (s : Finset ι) (f : ι → List V → ℝ) :
    walkMean K n u (fun xs ↦ ∑ i ∈ s, f i xs) = ∑ i ∈ s, walkMean K n u (f i) := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    simp only [walkMean, ih, mul_sum]
    exact sum_comm

private theorem walkMean_mono (nonneg : ∀ u v, 0 ≤ K u v) {n : ℕ} {u : V} {f g : List V → ℝ}
    (bound : ∀ xs, xs.length = n+1 → f xs ≤ g xs) :
    walkMean K n u f ≤ walkMean K n u g := by
  induction n generalizing u f g with
  | zero => exact bound [u] rfl
  | succ n ih =>
    exact sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_left
      (ih (fun xs len ↦ bound (u :: xs) (by simp [len]))) (nonneg u v))

private theorem walkMean_congr {n : ℕ} {u : V} {f g : List V → ℝ}
    (eq : ∀ xs, xs.length = n+1 → f xs = g xs) :
    walkMean K n u f = walkMean K n u g := by
  induction n generalizing u f g with
  | zero => exact eq [u] rfl
  | succ n ih =>
    exact sum_congr rfl (fun v _ ↦ congrArg (K u v * ·)
      (ih (fun xs len ↦ eq (u :: xs) (by simp [len]))))

private theorem walkMean_mono_on_traces (nonneg : ∀ u v, 0 ≤ K u v)
    {R : V → V → Prop} (valid : ∀ u v, K u v ≠ 0 → R u v)
    {n : ℕ} {u : V} {f g : List V → ℝ}
    (bound : ∀ xs, xs.head? = some u → xs.IsChain R → f xs ≤ g xs) :
    walkMean K n u f ≤ walkMean K n u g := by
  induction n generalizing u f g with
  | zero => exact bound [u] rfl (by simp)
  | succ n ih =>
    apply sum_le_sum
    intro v _
    by_cases zero : K u v = 0
    · rw [zero, zero_mul, zero_mul]
    · apply mul_le_mul_of_nonneg_left _ (nonneg u v)
      apply ih
      intro xs head rest
      apply bound (u :: xs) rfl
      exact rest.cons' (fun w hw ↦ (Option.some.inj (head.symm.trans hw)) ▸ valid u v zero)

/-- The time-`t` marginal of a finite Markov walk is the `t`th kernel power. -/
theorem walkMean_vertex [DecidableEq V] (row : ∀ u, ∑ v, K u v = 1) {n t : ℕ} (within : t ≤ n)
    (u z : V) :
    walkMean K n u (fun xs ↦ 𝟙ₑ (xs[t]? = some z)) = (K ^ t) u z := by
  classical
  induction n generalizing t u with
  | zero =>
    have eq : t = 0 := Nat.eq_zero_of_le_zero within
    subst t
    simp [walkMean, eventIndicator, Matrix.one_apply]
  | succ n ih =>
    cases t with
    | zero =>
      simp only [walkMean, List.getElem?_cons_zero, Option.some.injEq, walkMean_const K row,
        ← sum_mul, row, one_mul, pow_zero]
      simp [eventIndicator, Matrix.one_apply]
    | succ t =>
      simp only [walkMean, List.getElem?_cons_succ,
        ih (Nat.le_of_succ_le_succ within), pow_succ' K t, Matrix.mul_apply]

private theorem power_nonneg [DecidableEq V] (nonneg : ∀ u v, 0 ≤ K u v) (t : ℕ) (u z : V) :
    0 ≤ (K^t) u z := by
  induction t generalizing u with
  | zero => simp [Matrix.one_apply]; split <;> positivity
  | succ t ih =>
    rw [pow_succ' K t, Matrix.mul_apply]
    exact sum_nonneg (fun v _ ↦ mul_nonneg (nonneg u v) (ih v))

private theorem walkMean_vertex_le [DecidableEq V] (row : ∀ u, ∑ v, K u v = 1)
    (nonneg : ∀ u v, 0 ≤ K u v) (n t : ℕ) (u z : V) :
    walkMean K n u (fun xs ↦ 𝟙ₑ (xs[t]? = some z)) ≤ (K ^ t) u z := by
  by_cases inside : t ≤ n
  · exact (walkMean_vertex K row inside u z).le
  · have zero : walkMean K n u (fun xs ↦ 𝟙ₑ (xs[t]? = some z)) = 0 := by
      rw [← walkMean_const K row n u 0]
      apply walkMean_congr
      intro xs len
      simp [eventIndicator, List.getElem?_eq_none (by omega : xs.length ≤ t)]
    rw [zero]
    exact power_nonneg K nonneg t u z

/-- Independent finite walks started at the two endpoints of a prescribed arc. -/
noncomputable def twoWalkMean (n m : ℕ) (u v : V) (f : List V → List V → ℝ) : ℝ :=
  walkMean K n u (fun xs ↦ walkMean K m v (f xs))

private theorem twoWalkMean_mono (nonneg : ∀ u v, 0 ≤ K u v)
    {n m : ℕ} {u v : V} {f g : List V → List V → ℝ}
    (bound : ∀ xs ys, xs.length = n+1 → ys.length = m+1 → f xs ys ≤ g xs ys) :
    twoWalkMean K n m u v f ≤ twoWalkMean K n m u v g :=
  walkMean_mono K nonneg (fun xs hx ↦
    walkMean_mono K nonneg (fun ys hy ↦ bound xs ys hx hy))

private theorem twoWalkMean_mono_on_traces (nonneg : ∀ u v, 0 ≤ K u v)
    {R : V → V → Prop} (valid : ∀ u v, K u v ≠ 0 → R u v)
    {n m : ℕ} {u v : V} {f g : List V → List V → ℝ}
    (bound : ∀ xs ys, xs.head? = some u → ys.head? = some v →
      xs.IsChain R → ys.IsChain R → f xs ys ≤ g xs ys) :
    twoWalkMean K n m u v f ≤ twoWalkMean K n m u v g :=
  walkMean_mono_on_traces K nonneg valid (fun xs xhead xchain ↦
    walkMean_mono_on_traces K nonneg valid (fun ys yhead ychain ↦
      bound xs ys xhead yhead xchain ychain))

private theorem twoWalkMean_product (n m : ℕ) (u v : V) (f g : List V → ℝ) :
    twoWalkMean K n m u v (fun xs ys ↦ f xs * g ys) =
      walkMean K n u f * walkMean K m v g := by
  simp only [twoWalkMean, walkMean_scale]
  conv_lhs => arg 4; intro xs; rw [mul_comm]
  rw [walkMean_scale, mul_comm]

private theorem twoWalkMean_add (n m : ℕ) (u v : V) (f g : List V → List V → ℝ) :
    twoWalkMean K n m u v (fun xs ys ↦ f xs ys + g xs ys) =
      twoWalkMean K n m u v f + twoWalkMean K n m u v g := by
  simp only [twoWalkMean, walkMean_add]

private theorem twoWalkMean_sum {ι : Type*} (n m : ℕ) (u v : V) (s : Finset ι)
    (f : ι → List V → List V → ℝ) :
    twoWalkMean K n m u v (fun xs ys ↦ ∑ i ∈ s, f i xs ys) =
      ∑ i ∈ s, twoWalkMean K n m u v (f i) := by
  simp only [twoWalkMean, walkMean_sum]

/-- Sum the probabilities of stationary trajectories with a specified
central arc `u :: middle ++ [v]`, weighting their two side traces by `f`.
The prefix is read backward and the suffix forward, both including their
initial endpoints. -/
noncomputable def specifiedArcMass (n m : ℕ) (u v : V) (middle : List V)
    (f : List V → List V → ℝ) : ℝ :=
  ∑ l : Fin n → V, ∑ r : Fin m → V,
    (1 / (Fintype.card V : ℝ)) *
      walkWeight K ((List.ofFn l).reverse ++ u :: (middle ++ v :: List.ofFn r)) *
      f (u :: List.ofFn l) (v :: List.ofFn r)

/-- With a symmetric stationary kernel, conditioning on the positive-mass
specified arc leaves two independent walks from its endpoints. -/
theorem specifiedArcMass_div_eq_twoWalkMean (symm : K.IsSymm)
    (row : ∀ u, ∑ v, K u v = 1) [Nonempty V]
    (n m : ℕ) (u v : V) (middle : List V)
    (positive : 0 < walkWeight K (u :: middle ++ [v])) (f : List V → List V → ℝ) :
    specifiedArcMass K n m u v middle f /
        specifiedArcMass K n m u v middle (fun _ _ ↦ 1) =
      twoWalkMean K n m u v f := by
  let c := (1 / (Fintype.card V : ℝ)) * walkWeight K (u :: middle ++ [v])
  have factor (g : List V → List V → ℝ) :
      specifiedArcMass K n m u v middle g = c * twoWalkMean K n m u v g := by
    unfold specifiedArcMass twoWalkMean
    rw [walkMean_eq_sum_weight K n u]
    simp_rw [walkMean_eq_sum_weight K m v, mul_sum]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro r _
    rw [walkWeight_splice K _ _ u, ← List.reverse_cons, walkWeight_reverse K symm,
      show u :: (middle ++ v :: List.ofFn r) = (u :: middle) ++ v :: List.ofFn r from rfl,
      walkWeight_splice K _ _ v]
    dsimp only [c]
    ring
  have nn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have ne : c ≠ 0 := (mul_pos (one_div_pos.mpr nn) positive).ne'
  rw [factor f, factor (fun _ _ ↦ 1)]
  simp only [twoWalkMean, walkMean_const K row, mul_one]
  exact mul_div_cancel_left₀ _ ne

omit [Fintype V] in
private theorem indicator_nonneg (p : Prop) : 0 ≤ 𝟙ₑ p := by
  by_cases h : p <;> simp [eventIndicator, h]

private theorem meet_indicator (xs ys : List V) (b c : ℕ) :
    𝟙ₑ (∃ z, xs[b]? = some z ∧ ys[c]? = some z) =
      ∑ z, 𝟙ₑ (xs[b]? = some z) * 𝟙ₑ (ys[c]? = some z) := by
  cases xs[b]? with
  | none => simp [eventIndicator]
  | some x =>
    have term (z : V) :
        𝟙ₑ (some x = some z) * 𝟙ₑ (ys[c]? = some z) =
        if z = x then 𝟙ₑ (ys[c]? = some x) else 0 := by
      by_cases h : z = x
      · subst z; simp [eventIndicator]
      · simp [eventIndicator, h, Ne.symm h]
    simp_rw [term]
    simp

/-- The probability that two independent walks agree at times `b,c`. -/
theorem twoWalkMean_meeting [DecidableEq V] (row : ∀ u, ∑ v, K u v = 1) {n m b c : ℕ}
    (hb : b ≤ n) (hc : c ≤ m) (u v : V) :
    twoWalkMean K n m u v (fun xs ys ↦
      𝟙ₑ (∃ z, xs[b]? = some z ∧ ys[c]? = some z)) =
      ∑ z, (K ^ b) u z * (K ^ c) v z := by
  simp_rw [meet_indicator, twoWalkMean_sum, twoWalkMean_product, walkMean_vertex K row hb,
    walkMean_vertex K row hc]

private theorem twoWalkMean_meeting_le [DecidableEq V] (row : ∀ u, ∑ v, K u v = 1)
    (nonneg : ∀ u v, 0 ≤ K u v) (n m b c : ℕ) (u v : V) :
    twoWalkMean K n m u v (fun xs ys ↦ 𝟙ₑ (∃ z, xs[b]? = some z ∧ ys[c]? = some z)) ≤
      ∑ z, (K ^ b) u z * (K ^ c) v z := by
  simp_rw [meet_indicator, twoWalkMean_sum, twoWalkMean_product]
  have nn (z : V) : 0 ≤ walkMean K m v (fun xs ↦ 𝟙ₑ (xs[c]? = some z)) := by
    rw [← walkMean_const K row m v 0]
    exact walkMean_mono K nonneg (fun _ _ ↦ indicator_nonneg _)
  exact sum_le_sum (fun z _ ↦ mul_le_mul (walkMean_vertex_le K row nonneg n b u z)
    (walkMean_vertex_le K row nonneg m c v z) (nn z)
    (power_nonneg K nonneg b u z))

/-- A window test uses the first `k` steps on either side of a specified arc.
There is no return to the gadget at positive times and the two sides do not meet.
The endpoints themselves are included in the meeting test. -/
def ArcWindowSafe (A : Finset V) (k : ℕ) (xs ys : List V) : Prop :=
  (∀ t z, 0 < t → t ≤ k → xs[t]? = some z → z ∉ A) ∧
  (∀ t z, 0 < t → t ≤ k → ys[t]? = some z → z ∉ A) ∧
  ∀ b c z, b ≤ k → c ≤ k → xs[b]? = some z → ys[c]? ≠ some z

/-- The same tests over the complete finite traces, with no time cutoff. -/
def ArcSafe (A : Finset V) (xs ys : List V) : Prop :=
  (∀ t z, 0 < t → xs[t]? = some z → z ∉ A) ∧
  (∀ t z, 0 < t → ys[t]? = some z → z ∉ A) ∧
  ∀ (b c : ℕ) z, xs[b]? = some z → ys[c]? ≠ some z

private theorem walkMean_take (row : ∀ u, ∑ v, K u v = 1) (k n : ℕ) (h : k ≤ n)
    (u : V) (f : List V → ℝ) :
    walkMean K n u (fun xs ↦ f (xs.take (k + 1))) = walkMean K k u f := by
  induction k generalizing n u f with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [walkMean, walkMean_const K row, ← sum_mul, row]
  | succ k ih =>
    obtain _ | n := n
    · omega
    simp only [walkMean, List.take_succ_cons]
    exact sum_congr rfl (fun v _ ↦ congrArg (K u v * ·)
      (ih n (by omega) v (fun xs ↦ f (u :: xs))))

omit [Fintype V] in
private theorem arcWindowSafe_take (A : Finset V) (k : ℕ) (xs ys : List V) :
    ArcWindowSafe A k (xs.take (k + 1)) (ys.take (k + 1)) ↔ ArcWindowSafe A k xs ys := by
  have hx (t : ℕ) (ht : t ≤ k) := List.getElem?_take_of_lt (l := xs) (Nat.lt_succ_of_le ht)
  have hy (t : ℕ) (ht : t ≤ k) := List.getElem?_take_of_lt (l := ys) (Nat.lt_succ_of_le ht)
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩
  · intro t z pos ht hit
    exact h.1 t z pos ht ((hx t ht).trans hit)
  · intro t z pos ht hit
    exact h.2.1 t z pos ht ((hy t ht).trans hit)
  · intro b c z hb hc hit meet
    exact h.2.2 b c z hb hc ((hx b hb).trans hit) ((hy c hc).trans meet)
  · intro t z pos ht hit
    exact h.1 t z pos ht ((hx t ht).symm.trans hit)
  · intro t z pos ht hit
    exact h.2.1 t z pos ht ((hy t ht).symm.trans hit)
  · intro b c z hb hc hit meet
    exact h.2.2 b c z hb hc ((hx b hb).symm.trans hit) ((hy c hc).symm.trans meet)

/-- The window test has the same mass when the walks are sampled only up to `k`. -/
theorem arcWindowMean_eq_truncated (row : ∀ u, ∑ v, K u v = 1) (A : Finset V)
    (u v : V) {k n m : ℕ} (hn : k ≤ n) (hm : k ≤ m) :
    twoWalkMean K n m u v (fun xs ys ↦ 𝟙ₑ (ArcWindowSafe A k xs ys)) =
      twoWalkMean K k k u v (fun xs ys ↦ 𝟙ₑ (ArcSafe A xs ys)) := by
  have full (xs ys : List V) (hx : xs.length = k + 1) (hy : ys.length = k + 1) :
      ArcWindowSafe A k xs ys ↔ ArcSafe A xs ys := by
    have time {zs : List V} {t : ℕ} {z : V} (len : zs.length = k + 1)
        (hit : zs[t]? = some z) : t ≤ k := by
      have ht := (List.getElem?_eq_some_iff.mp hit).choose
      omega
    constructor
    · intro h
      exact ⟨fun t z pos hit ↦ h.1 t z pos (time hx hit) hit,
        fun t z pos hit ↦ h.2.1 t z pos (time hy hit) hit,
        fun b c z hit meet ↦ h.2.2 b c z (time hx hit) (time hy meet) hit meet⟩
    · exact fun h ↦ ⟨fun t z pos _ ↦ h.1 t z pos, fun t z pos _ ↦ h.2.1 t z pos,
        fun b c z _ _ ↦ h.2.2 b c z⟩
  calc
    _ = twoWalkMean K n m u v
        (fun xs ys ↦ 𝟙ₑ (ArcWindowSafe A k (xs.take (k + 1)) (ys.take (k + 1)))) := by
      simp_rw [arcWindowSafe_take]
    _ = twoWalkMean K k k u v (fun xs ys ↦ 𝟙ₑ (ArcWindowSafe A k xs ys)) := by
      unfold twoWalkMean
      trans walkMean K n u (fun xs ↦
        walkMean K k v (fun ys ↦ 𝟙ₑ (ArcWindowSafe A k (xs.take (k + 1)) ys)))
      · exact walkMean_congr K (fun xs _ ↦ walkMean_take K row k m hm v
          (fun ys ↦ 𝟙ₑ (ArcWindowSafe A k (xs.take (k + 1)) ys)))
      · exact walkMean_take K row k n hn u (fun xs ↦
          walkMean K k v (fun ys ↦ 𝟙ₑ (ArcWindowSafe A k xs ys)))
    _ = _ := walkMean_congr K (fun xs hx ↦ walkMean_congr K (fun ys hy ↦
      congrArg eventIndicator (propext (full xs ys hx hy))))

private noncomputable def returnCount (A : Finset V) (k B : ℕ) (xs : List V) : ℝ :=
  ∑ t ∈ range B, ∑ z ∈ A, 𝟙ₑ (k < t ∧ xs[t]? = some z)

private noncomputable def meetCount (k B : ℕ) (xs ys : List V) : ℝ :=
  ∑ b ∈ range B, ∑ c ∈ range B,
    𝟙ₑ ((k < b ∨ k < c) ∧ ∃ z, xs[b]? = some z ∧ ys[c]? = some z)

omit [Fintype V] in
private theorem returnCount_nonneg (A : Finset V) (k B : ℕ) (xs : List V) :
    0 ≤ returnCount A k B xs :=
  sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ indicator_nonneg _))

omit [Fintype V] in
private theorem meetCount_nonneg (k B : ℕ) (xs ys : List V) :
    0 ≤ meetCount k B xs ys :=
  sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ indicator_nonneg _))

omit [Fintype V] in
private theorem returnCount_one {A : Finset V} {k B : ℕ} {xs : List V} {t : ℕ} {z : V}
    (late : k < t) (within : t < B) (visit : xs[t]? = some z) (mem : z ∈ A) :
    1 ≤ returnCount A k B xs := by
  have term : (1 : ℝ) = 𝟙ₑ (k < t ∧ xs[t]? = some z) := by simp [eventIndicator, late, visit]
  rw [term]
  calc
    _ ≤ ∑ z ∈ A, 𝟙ₑ (k < t ∧ xs[t]? = some z) :=
      single_le_sum (fun _ _ ↦ indicator_nonneg _) mem
    _ ≤ _ := single_le_sum (f := fun j ↦ ∑ z ∈ A, 𝟙ₑ (k < j ∧ xs[j]? = some z))
      (fun _ _ ↦ sum_nonneg (fun _ _ ↦ indicator_nonneg _)) (mem_range.mpr within)

omit [Fintype V] in
private theorem meetCount_one {k B : ℕ} {xs ys : List V} {b c : ℕ} {z : V}
    (late : k < b ∨ k < c) (bw : b < B) (cw : c < B)
    (x : xs[b]? = some z) (y : ys[c]? = some z) : 1 ≤ meetCount k B xs ys := by
  have hit : ∃ z, xs[b]? = some z ∧ ys[c]? = some z := ⟨z, x, y⟩
  have term : (1 : ℝ) = 𝟙ₑ ((k < b ∨ k < c) ∧ ∃ z, xs[b]? = some z ∧ ys[c]? = some z) := by
    simp [eventIndicator, late, hit]
  rw [term]
  calc
    _ ≤ ∑ c ∈ range B,
        𝟙ₑ ((k < b ∨ k < c) ∧ ∃ z, xs[b]? = some z ∧ ys[c]? = some z) :=
      single_le_sum (fun _ _ ↦ indicator_nonneg _) (mem_range.mpr cw)
    _ ≤ _ := single_le_sum (f := fun i ↦ ∑ j ∈ range B,
      𝟙ₑ ((k < i ∨ k < j) ∧ ∃ z, xs[i]? = some z ∧ ys[j]? = some z))
      (fun _ _ ↦ sum_nonneg (fun _ _ ↦ indicator_nonneg _)) (mem_range.mpr bw)

omit [Fintype V] in
private theorem window_indicator_bound (A : Finset V) (k B : ℕ)
    (xs ys : List V) (xlen : xs.length ≤ B) (ylen : ys.length ≤ B) :
    𝟙ₑ (ArcWindowSafe A k xs ys) ≤
      𝟙ₑ (ArcSafe A xs ys) + (returnCount A k B xs + returnCount A k B ys + meetCount k B xs ys) := by
  have a := returnCount_nonneg A k B xs
  have b := returnCount_nonneg A k B ys
  have c := meetCount_nonneg k B xs ys
  by_cases win : ArcWindowSafe A k xs ys
  · by_cases safe : ArcSafe A xs ys
    · simp only [eventIndicator, if_pos win, if_pos safe]
      linarith
    · simp only [eventIndicator, if_pos win, if_neg safe, zero_add]
      by_contra! small
      have xSmall : returnCount A k B xs < 1 := by linarith
      have ySmall : returnCount A k B ys < 1 := by linarith
      have mSmall : meetCount k B xs ys < 1 := by linarith
      apply safe
      refine ⟨?_, ?_, ?_⟩
      · intro t z pos x mem
        by_cases within : t ≤ k
        · exact win.1 t z pos within x mem
        · have bound := (List.getElem?_eq_some_iff.mp x).choose
          exact (not_le_of_gt xSmall) (returnCount_one (by omega) (by omega) x mem)
      · intro t z pos y mem
        by_cases within : t ≤ k
        · exact win.2.1 t z pos within y mem
        · have bound := (List.getElem?_eq_some_iff.mp y).choose
          exact (not_le_of_gt ySmall) (returnCount_one (by omega) (by omega) y mem)
      · intro b c z hx hy
        by_cases within : b ≤ k ∧ c ≤ k
        · exact win.2.2 b c z within.1 within.2 hx hy
        · have bx := (List.getElem?_eq_some_iff.mp hx).choose
          have cy := (List.getElem?_eq_some_iff.mp hy).choose
          exact (not_le_of_gt mSmall) (meetCount_one (by omega) (by omega) (by omega) hx hy)
  · rw [show 𝟙ₑ (ArcWindowSafe A k xs ys) = 0 by simp [eventIndicator, win]]
    linarith [indicator_nonneg (ArcSafe A xs ys)]

open private geometric_tail_le from Erdos64.ExpanderExactCycles

private theorem returnMean_le [DecidableEq V] (row : ∀ u, ∑ v, K u v = 1)
    (nonneg : ∀ u v, 0 ≤ K u v)
    (ρ : ℝ) (hn : 0 ≤ ρ) (hl : ρ < 1)
    (mix : ∀ t u v, (K^t) u v ≤ 1 / (Fintype.card V : ℝ) + ρ^t)
    (A : Finset V) (k B n : ℕ) (u : V) :
    walkMean K n u (returnCount A k B) ≤
      A.card * ((B : ℝ) / Fintype.card V + ρ^(k+1)/(1-ρ)) := by
  have divNN : 0 ≤ (1:ℝ) / (Fintype.card V : ℝ) := by positivity
  unfold returnCount
  simp only [walkMean_sum]
  calc
    _ ≤ ∑ t ∈ range B, ∑ z ∈ A,
        (1/(Fintype.card V : ℝ) + if k+1 ≤ t then ρ^t else 0) := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro z _
      by_cases late : k+1 ≤ t
      · have lt : k < t := late
        simp only [lt, late, true_and, if_true]
        exact (walkMean_vertex_le K row nonneg n t u z).trans (mix t u z)
      · have notlt : ¬ k < t := late
        simpa only [late, if_false, notlt, false_and, eventIndicator, walkMean_const K row, add_zero]
          using divNN
    _ = A.card * ((B : ℝ) / Fintype.card V + ∑ t ∈ range B, if k+1 ≤ t then ρ^t else 0) := by
      simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, card_range]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (geometric_tail_le ρ hn hl B (k+1)) _)
      (by positivity)

private theorem meetMean_le [DecidableEq V] (row : ∀ u, ∑ v, K u v = 1)
    (nonneg : ∀ u v, 0 ≤ K u v)
    (symm : K.IsSymm) (ρ : ℝ) (hn : 0 ≤ ρ) (hl : ρ < 1)
    (mix : ∀ t u v, (K^t) u v ≤ 1 / (Fintype.card V : ℝ) + ρ^t)
    (n m k B : ℕ) (u v : V) :
    twoWalkMean K n m u v (meetCount k B) ≤
      (B : ℝ)^2 / Fintype.card V + 2 * (ρ^(k+1)/(1-ρ)) * (1/(1-ρ)) := by
  unfold meetCount
  simp only [twoWalkMean_sum]
  apply le_trans _ (meeting_tail_sum_le K symm u v ρ hn hl (fun t ↦ mix t u v) B (k+1))
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro c _
  by_cases late : k+1 ≤ b ∨ k+1 ≤ c
  · have hit : k < b ∨ k < c := late
    simpa only [hit, late, true_and, if_true] using twoWalkMean_meeting_le K row nonneg n m b c u v
  · have miss : ¬ (k < b ∨ k < c) := late
    simp [miss, late, twoWalkMean, eventIndicator, walkMean_const K row]

/-- A successful radius-`k` test of a prescribed arc loses at most the
late return and late meeting costs when extended to the two full finite walks.
`B` is a common bound on the numbers of sampled time indices. -/
theorem arc_window_mass_le_full_add [DecidableEq V] (row : ∀ u, ∑ v, K u v = 1)
    (nonneg : ∀ u v, 0 ≤ K u v) (symm : K.IsSymm) (ρ : ℝ) (hn : 0 ≤ ρ) (hl : ρ < 1)
    (mix : ∀ t u v, (K^t) u v ≤ 1 / (Fintype.card V : ℝ) + ρ^t)
    (A : Finset V) (k n m B : ℕ) (u v : V) (left : n+1 ≤ B) (right : m+1 ≤ B) :
    twoWalkMean K n m u v (fun xs ys ↦ 𝟙ₑ (ArcWindowSafe A k xs ys)) ≤
      twoWalkMean K n m u v (fun xs ys ↦ 𝟙ₑ (ArcSafe A xs ys)) +
        (2 * (A.card : ℝ) * ((B : ℝ)/Fintype.card V + ρ^(k+1)/(1-ρ)) +
          ((B : ℝ)^2 / Fintype.card V + 2 * (ρ^(k+1)/(1-ρ)) * (1/(1-ρ)))) := by
  have le := twoWalkMean_mono K nonneg (n := n) (m := m) (u := u) (v := v)
    (fun xs ys hx hy ↦ window_indicator_bound A k B xs ys (hx ▸ left) (hy ▸ right))
  simp only [twoWalkMean_add] at le
  have leftEq : twoWalkMean K n m u v (fun xs _ ↦ returnCount A k B xs) =
      walkMean K n u (returnCount A k B) := by
    simp only [twoWalkMean, walkMean_const K row]
  have rightEq : twoWalkMean K n m u v (fun _ ys ↦ returnCount A k B ys) =
      walkMean K m v (returnCount A k B) := by
    simp only [twoWalkMean, walkMean_const K row]
  rw [leftEq, rightEq] at le
  have lb := returnMean_le K row nonneg ρ hn hl mix A k B n u
  have rb := returnMean_le K row nonneg ρ hn hl mix A k B m v
  have mb := meetMean_le K row nonneg symm ρ hn hl mix n m k B u v
  linarith

end FiniteWalk

section Erasure

variable {V : Type*} [DecidableEq V]

private def eraseStep (stack : List V) (v : V) : List V :=
  if v ∈ stack then stack.dropWhile (fun w ↦ decide (w ≠ v)) else v :: stack

/-- Chronological loop erasure: maintain a stack with the last visited
vertex at its head, and pop back to that vertex on a repeat. -/
def chronologicalErase (xs : List V) : List V := (xs.foldl eraseStep []).reverse

private theorem eraseStep_mem {stack : List V} {v x : V} (h : x ∈ eraseStep stack v) :
    x = v ∨ x ∈ stack := by
  unfold eraseStep at h
  split at h
  · exact Or.inr (List.dropWhile_sublist _ |>.subset h)
  · exact List.mem_cons.mp h

private theorem stack_mem {xs stack : List V} {x : V}
    (h : x ∈ xs.foldl eraseStep stack) : x ∈ xs ∨ x ∈ stack := by
  induction xs generalizing stack with
  | nil => exact Or.inr h
  | cons v vs ih =>
    rcases ih h with mem | mem
    · exact Or.inl (List.mem_cons_of_mem _ mem)
    · exact (eraseStep_mem mem).elim (fun eq ↦ Or.inl (List.mem_cons.mpr (Or.inl eq))) Or.inr

private theorem stack_nodup (xs stack : List V) (hd : stack.Nodup) :
    (xs.foldl eraseStep stack).Nodup := by
  induction xs generalizing stack with
  | nil => exact hd
  | cons v vs ih =>
    apply ih
    unfold eraseStep
    split
    · exact hd.sublist (List.dropWhile_sublist _)
    · rename_i outside
      exact List.nodup_cons.mpr ⟨outside, hd⟩

theorem chronologicalErase_nodup (xs : List V) : (chronologicalErase xs).Nodup :=
  List.nodup_reverse.mpr (stack_nodup _ _ (by simp))

private theorem eraseStep_head (stack : List V) (v : V) : (eraseStep stack v).head? = some v := by
  by_cases hit : v ∈ stack
  · rw [eraseStep, if_pos hit]
    let p (w : V) := decide (w ≠ v)
    have ne : stack.dropWhile p ≠ [] := by
      intro nil
      have eq := List.dropWhile_eq_nil_iff.mp nil v hit
      simp [p] at eq
    rw [List.head?_eq_some_head ne]
    have head := List.head_dropWhile_not p ne
    simp [p] at head
    simpa [p] using congrArg some head
  · simp [eraseStep, hit]

private theorem stack_chain (G : SimpleGraph V) (xs stack : List V) (last : V)
    (good : (last :: xs).IsChain (fun a b ↦ a = b ∨ G.Adj a b))
    (chain : stack.IsChain fun a b ↦ G.Adj b a) (head : stack.head? = some last) :
    (xs.foldl eraseStep stack).IsChain (fun a b ↦ G.Adj b a) := by
  induction xs generalizing last stack with
  | nil => exact chain
  | cons v vs ih =>
    obtain ⟨next, rest⟩ := List.isChain_cons_cons.mp good
    apply ih (eraseStep stack v) (last := v) rest _ (eraseStep_head stack v)
    unfold eraseStep
    split
    · exact chain.suffix (List.dropWhile_suffix _)
    · rename_i outside
      apply chain.cons'
      intro b hb
      have hl : b = last := Option.some.inj (hb.symm.trans head)
      subst b
      exact next.resolve_left (fun eq ↦ outside (eq ▸ List.mem_of_mem_head? head))

/-- A lazy graph walk erases to a path in the original graph. -/
theorem chronologicalErase_chain (G : SimpleGraph V) (xs : List V)
    (walk : xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b)) :
    (chronologicalErase xs).IsChain G.Adj := by
  cases xs with
  | nil => simp [chronologicalErase]
  | cons v vs =>
    apply List.isChain_reverse.mpr
    have h := stack_chain G vs [v] v walk (by simp) rfl
    simpa only [chronologicalErase, List.foldl_cons, eraseStep, List.not_mem_nil, if_false] using h

omit [DecidableEq V] in
private theorem arc_splice_chain (G : SimpleGraph V) {u v : V} (arc : G.Walk u v)
    {xs ys suffix : List V} (xhead : xs.head? = some u) (yhead : ys.head? = some v)
    (xchain : xs.IsChain fun a b ↦ a = b ∨ G.Adj a b)
    (ychain : ys.IsChain fun a b ↦ a = b ∨ G.Adj a b)
    (initial : suffix.IsPrefix ys.tail) :
    (xs.tail.reverse ++ arc.support ++ suffix).IsChain (fun a b ↦ a = b ∨ G.Adj a b) := by
  let R (a b : V) := a = b ∨ G.Adj a b
  have front : (xs.tail.reverse ++ [u]).IsChain R := by
    cases xs with
    | nil => simp at xhead
    | cons x xs =>
      have eq : x = u := Option.some.inj xhead
      subst x
      have hr : ((u :: xs).reverse).IsChain R := by
        apply List.isChain_reverse.mpr
        exact xchain.imp (fun _ _ h ↦ h.elim (fun eq ↦ Or.inl eq.symm) (fun h ↦ Or.inr h.symm))
      simpa using hr
  have rear : (v :: suffix).IsChain R := by
    cases ys with
    | nil => simp at yhead
    | cons y ys =>
      have eq : y = v := Option.some.inj yhead
      subst y
      obtain ⟨rest, hc⟩ := initial
      change suffix ++ rest = ys at hc
      rw [← hc] at ychain
      exact ychain.left_of_append
  have ahead : arc.support.head? = some u := by
    simp [List.head?_eq_some_head arc.support_ne_nil, arc.head_support]
  have alast : arc.support.getLast? = some v := by
    simp [List.getLast?_eq_some_getLast arc.support_ne_nil, arc.getLast_support]
  have arcChain : arc.support.IsChain R := arc.isChain_adj_support.imp (fun _ _ h ↦ Or.inr h)
  obtain ⟨xpart, _, firstEdge⟩ := List.isChain_append.mp front
  have first : (xs.tail.reverse ++ arc.support).IsChain R := by
    apply xpart.append arcChain
    intro x hx y hy
    rw [ahead] at hy
    exact firstEdge x hx y (by simpa using hy)
  apply first.append rear.tail
  intro x hx y hy
  rw [List.getLast?_append_of_ne_nil _ arc.support_ne_nil, alast] at hx
  have eq : v = x := Option.some.inj hx
  subst x
  exact rear.rel_head? hy

private theorem dropUntil_append (xs ys : List V) (v : V) (mem : v ∈ xs) :
    (xs ++ ys).dropWhile (fun w ↦ decide (w ≠ v)) =
      xs.dropWhile (fun w ↦ decide (w ≠ v)) ++ ys := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases eq : x = v
    · simp [eq]
    · have keep : v ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simpa [eq] using ih keep

private theorem step_append_fixed (stack fixed : List V) (v : V) (outside : v ∉ fixed) :
    eraseStep (stack ++ fixed) v = eraseStep stack v ++ fixed := by
  by_cases mem : v ∈ stack
  · simp only [eraseStep, List.mem_append, mem, true_or, if_true]
    exact dropUntil_append stack fixed v mem
  · simp [eraseStep, mem, outside]

private theorem stack_append_fixed (xs stack fixed : List V) (dis : List.Disjoint xs fixed) :
    xs.foldl eraseStep (stack ++ fixed) = xs.foldl eraseStep stack ++ fixed := by
  induction xs generalizing stack with
  | nil => rfl
  | cons v vs ih =>
    change vs.foldl eraseStep (eraseStep (stack ++ fixed) v) = _
    rw [step_append_fixed stack fixed v (fun hv ↦ List.disjoint_left.mp dis (by simp) hv)]
    exact ih _ (List.disjoint_left.mpr (fun x hx hf ↦
      List.disjoint_left.mp dis (List.mem_cons_of_mem _ hx) hf))

private theorem stack_fresh (xs stack : List V) (simple : xs.Nodup)
    (dis : List.Disjoint xs stack) : xs.foldl eraseStep stack = xs.reverse ++ stack := by
  induction xs generalizing stack with
  | nil => rfl
  | cons v vs ih =>
    have no : v ∉ stack := fun mem ↦ List.disjoint_left.mp dis (by simp) mem
    have ds : List.Disjoint vs (v :: stack) := by
      apply List.disjoint_left.mpr
      intro x hx hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (List.nodup_cons.mp simple).1 hx
      · exact List.disjoint_left.mp dis (List.mem_cons_of_mem _ hx) hz
    simpa [eraseStep, no, List.reverse_cons, List.append_assoc] using
      ih (v :: stack) simple.of_cons ds

omit [DecidableEq V] in
private theorem getElem?_of_mem_tail {xs : List V} {x : V} (h : x ∈ xs.tail) :
    ∃ t, 0 < t ∧ xs[t]? = some x := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp h
    exact ⟨t+1, Nat.succ_pos _, by simpa using ht⟩

/-- Once a prescribed simple arc passes the full test, it survives
chronological erasure at every subsequent prefix. The paths around the
retained arc avoid the entire gadget, so a replacement route inside the
gadget cannot meet either of them. `xs` is the backward and `ys` the
forward trace, each including its initial endpoint. -/
theorem arc_preserved_after_erasure {A : Finset V} {xs ys arc suffix : List V}
    (safe : ArcSafe A xs ys) (simple : arc.Nodup) (inside : ∀ v ∈ arc, v ∈ A)
    (initial : suffix.IsPrefix ys.tail) :
    ∃ l r : List V, chronologicalErase (xs.tail.reverse ++ arc ++ suffix) = l ++ arc ++ r ∧
      ∀ v ∈ l ++ r, v ∉ A := by
  let before := xs.tail.reverse
  let L := before.foldl eraseStep []
  let R := suffix.foldl eraseStep []
  have beforeAvoid (x : V) (h : x ∈ before) : x ∉ A := by
    have hh : x ∈ xs.tail := List.mem_reverse.mp h
    obtain ⟨t, hp, ht⟩ := getElem?_of_mem_tail hh
    exact safe.1 t x hp ht
  have afterAvoid (x : V) (h : x ∈ suffix) : x ∉ A := by
    obtain ⟨t, hp, ht⟩ := getElem?_of_mem_tail (initial.sublist.subset h)
    exact safe.2.1 t x hp ht
  have beforeMem {x : V} (h : x ∈ L) : x ∈ before := (stack_mem h).resolve_right (by simp)
  have dis : List.Disjoint arc L := List.disjoint_left.mpr (fun x hx hL ↦
    beforeAvoid x (beforeMem hL) (inside x hx))
  have routesDisj : List.Disjoint suffix (arc.reverse ++ L) := by
    apply List.disjoint_left.mpr
    intro x hs he
    rcases List.mem_append.mp he with h | h
    · exact afterAvoid x hs (inside x (List.mem_reverse.mp h))
    · obtain ⟨b, _, hb⟩ := getElem?_of_mem_tail (List.mem_reverse.mp (beforeMem h))
      obtain ⟨c, _, hc⟩ := getElem?_of_mem_tail (initial.sublist.subset hs)
      exact safe.2.2 b c x hb hc
  refine ⟨L.reverse, R.reverse, ?_, ?_⟩
  · unfold chronologicalErase
    change ((before ++ arc ++ suffix).foldl eraseStep []).reverse = _
    rw [List.foldl_append, List.foldl_append]
    change (suffix.foldl eraseStep (arc.foldl eraseStep L)).reverse = _
    rw [stack_fresh arc L simple dis, ← List.nil_append (arc.reverse ++ L),
      stack_append_fixed suffix [] _ routesDisj]
    simp [R, List.reverse_append, List.append_assoc]
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact beforeAvoid x (beforeMem (List.mem_reverse.mp h))
    · exact afterAvoid x ((stack_mem (List.mem_reverse.mp h)).resolve_right (by simp))

end Erasure

open private lazyKernel_nonneg from Erdos64.ExpanderMixing

/-- The finite graph expansion bound controls the probability lost when
extending a successful window test to retention in every subsequent
chronologically erased prefix. The specified short arc is an actual path. -/
theorem lazy_arc_window_mass_le_retained_add {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} {h : ℝ}
    (positive : 0 < D) (hpos : 0 < h) (cap : ∀ u, G.degree u ≤ D)
    (expands : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (A : Finset V) (k n m B : ℕ) (left : n+1 ≤ B) (right : m+1 ≤ B)
    {u v : V} (arc : G.Walk u v) (simple : arc.IsPath) (inside : ∀ z ∈ arc.support, z ∈ A) :
    let K := lazyKernel G D
    let ρ := mixingRate D h
    twoWalkMean K n m u v (fun xs ys ↦ 𝟙ₑ (ArcWindowSafe A k xs ys)) ≤
      twoWalkMean K n m u v (fun xs ys ↦ 𝟙ₑ (∀ suffix : List V, suffix.IsPrefix ys.tail →
        ∃ l r : List V,
          chronologicalErase (xs.tail.reverse ++ arc.support ++ suffix) = l ++ arc.support ++ r ∧
          (l ++ arc.support ++ r).Nodup ∧ (l ++ arc.support ++ r).IsChain G.Adj ∧
          ∀ z ∈ l ++ r, z ∉ A)) +
        (2 * (A.card : ℝ) * ((B : ℝ)/Fintype.card V + ρ^(k+1)/(1-ρ)) +
          ((B : ℝ)^2 / Fintype.card V + 2 * (ρ^(k+1)/(1-ρ)) * (1/(1-ρ)))) := by
  dsimp only
  obtain ⟨pos, lt⟩ := mixingRate_pos_lt_one positive hpos
  have mix (t : ℕ) (x y : V) : (lazyKernel G D ^ t) x y ≤
      1 / (Fintype.card V : ℝ) + mixingRate D h ^ t := by
    have bound := lazyKernel_pointwise_mixing G positive hpos cap expands t x y
    have step := (le_abs_self _).trans bound
    linarith
  have window := arc_window_mass_le_full_add (lazyKernel G D) (lazyKernel_row G D)
    (lazyKernel_nonneg G positive cap) (lazyKernel_symm G D) _ pos.le lt mix
    A k n m B u v left right
  apply window.trans (add_le_add_right ?_ _)
  have valid (x y : V) (nonzero : lazyKernel G D x y ≠ 0) : x = y ∨ G.Adj x y := by
    by_contra! bad
    exact nonzero (by simp [lazyKernel, bad.1, bad.2])
  apply twoWalkMean_mono_on_traces _ (lazyKernel_nonneg G positive cap) valid
  intro xs ys xhead yhead xchain ychain
  by_cases safe : ArcSafe A xs ys
  · have retained (suffix : List V) (hs : suffix.IsPrefix ys.tail) :
        ∃ l r : List V,
          chronologicalErase (xs.tail.reverse ++ arc.support ++ suffix) = l ++ arc.support ++ r ∧
          (l ++ arc.support ++ r).Nodup ∧ (l ++ arc.support ++ r).IsChain G.Adj ∧
          ∀ z ∈ l ++ r, z ∉ A := by
      obtain ⟨l, r, eq, outside⟩ := arc_preserved_after_erasure safe simple.support_nodup inside hs
      have chain := chronologicalErase_chain G _
        (arc_splice_chain G arc xhead yhead xchain ychain hs)
      exact ⟨l, r, eq, eq ▸ chronologicalErase_nodup _, eq ▸ chain, outside⟩
    simp only [eventIndicator, if_pos safe, if_pos retained, le_refl]
  · exact (show 𝟙ₑ (ArcSafe A xs ys) = 0 by simp [eventIndicator, safe]) ▸ indicator_nonneg _

end Erdos64.ExpanderExactCycles
