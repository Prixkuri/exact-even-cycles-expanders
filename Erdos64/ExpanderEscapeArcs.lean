import Erdos64.ExpanderWalkWindows
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped BigOperators Classical

/-- The vertex set of a closed graph ball; unreachable vertices are excluded. -/
def rootedBall {V : Type*} (G : SimpleGraph V) (o : V) (r : ℕ) : Set V :=
  {v | G.edist o v ≤ r}

/-- Deterministic rooted local convergence: each fixed induced ball eventually agrees,
with its root identified. This is the pointwise notion, before taking laws of uniform roots. -/
def RootedLocallyConverges {V : Type*} {W : ℕ → Type*}
    (G : SimpleGraph V) (o : V) (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i) : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ i ≥ N,
    ∃ e : G.induce (rootedBall G o r) ≃g (H i).induce (rootedBall (H i) (root i) r),
      (e ⟨o, by simp [rootedBall]⟩ : W i) = root i

/-- The recursive expectation with finitely many successors at each vertex.
The ambient vertex type need not be finite. -/
noncomputable def localWalkMean {V : Type*} (next : V → Finset V) (K : Matrix V V ℝ) :
    ℕ → V → (List V → ℝ) → ℝ
  | 0, u, f => f [u]
  | n+1, u, f => ∑ v ∈ next u, K u v * localWalkMean next K n v (fun xs ↦ f (u :: xs))

theorem localWalkMean_eq_walkMean {V : Type*} [Fintype V] (next : V → Finset V)
    (K : Matrix V V ℝ) (outside : ∀ u v, v ∉ next u → K u v = 0)
    (n : ℕ) (u : V) (f : List V → ℝ) :
    localWalkMean next K n u f = walkMean K n u f := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    simp only [localWalkMean, walkMean, ih]
    exact sum_subset (subset_univ _) (fun v _ hv ↦ by rw [outside u v hv, zero_mul])

/-- The possible next vertices of the symmetric lazy walk on a locally finite graph. -/
noncomputable def lazySuccessors {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (u : V) : Finset V :=
  insert u (G.neighborFinset u)

/-- The symmetric lazy weights on a locally finite graph, using the same normalization
as the finite expander kernel. -/
noncomputable def localLazyKernel {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (D : ℕ) : Matrix V V ℝ := fun u v ↦
  (if u = v then 1 - (G.degree u : ℝ) * (1 / (2 * (D : ℝ))) else 0) +
    if G.Adj u v then 1 / (2 * (D : ℝ)) else 0

private theorem localLazyKernel_eq_lazyKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :
    localLazyKernel G D = lazyKernel G D := by
  ext u v
  by_cases eq : u = v <;> by_cases adj : G.Adj u v <;>
    simp [localLazyKernel, lazyKernel, eq, adj]

private theorem localLazyKernel_zero_outside {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (D : ℕ) (u v : V) (outside : v ∉ lazySuccessors G u) :
    localLazyKernel G D u v = 0 := by
  have h : v ≠ u ∧ ¬G.Adj u v := by simpa [lazySuccessors] using outside
  simp [localLazyKernel, Ne.symm h.1, h.2]

/-- The joint avoidance mass for two independent `k`-step lazy walks. -/
noncomputable def escapeMass {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (D : ℕ) (A : Finset V) (u v : V) (k : ℕ) : ℝ :=
  localWalkMean (lazySuccessors G) (localLazyKernel G D) k u (fun xs ↦
    localWalkMean (lazySuccessors G) (localLazyKernel G D) k v
      (fun ys ↦ eventIndicator (ArcSafe A xs ys)))

/-- Positive two-sided escape, expressed by a uniform lower bound over all finite horizons.
This is the decreasing-cylinder formulation of the infinite-walk event. -/
def SimultaneousEscape {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (D : ℕ) (A : Finset V) (u v : V) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∀ k : ℕ, p ≤ escapeMass G D A u v k

/-- The required output of the two escape-port branches: a nonempty set of positive
increments with gcd one or two, each witnessed by two routes in a finite gadget
and positive simultaneous escape from its endpoints. -/
def HasEscapeArcs {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (D : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧
    ∀ s ∈ S, 0 < s ∧
      ∃ (A : Finset V) (u v : V) (arc alt : G.Walk u v),
        arc.IsPath ∧ alt.IsPath ∧ (∀ z ∈ arc.support, z ∈ A) ∧
        (∀ z ∈ alt.support, z ∈ A) ∧ alt.length = arc.length + s ∧
        SimultaneousEscape G D A u v

/-- Deleting at most `b` vertices cannot separate off a nonempty finite shore.
The graph after deletion is allowed to have several infinite components. -/
def NoFiniteShore {V : Type*} (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ S F : Finset V, S.card ≤ b → Disjoint S F → F.Nonempty →
    ∃ x ∈ F, ∃ y, y ∉ F ∧ y ∉ S ∧ G.Adj x y

/-- The §6.19 escape-port proof obligation on a fixed infinite limit graph.
This proposition records the target to be proved by the two finite-shore cases. -/
def EscapeArcTarget {V : Type*} [Infinite V] (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (D : ℕ) (ρ : ℝ) : Prop :=
  G.Connected → (∀ u, 3 ≤ G.degree u ∧ G.degree u ≤ D) →
  (∃ u, ∃ c : G.Walk u u, c.IsCycle) → NoFiniteShore G 1 →
  0 < ρ → ρ < 1 →
  (∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
    (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) →
  HasEscapeArcs G D

section Chart

variable {U V : Type*} (e : U ↪ V)
  (next : U → Finset U) (K : Matrix U U ℝ) (next' : V → Finset V) (K' : Matrix V V ℝ)

/-- A finite-depth chart preserves the full outgoing row at each vertex reached
before the horizon. In particular it retains the holding weight, which uses the
degree in the ambient graph. -/
def WalkRowsAgree : ℕ → U → Prop
  | 0, _ => True
  | n+1, u => (next u).map e = next' (e u) ∧
      ∀ v ∈ next u, K u v = K' (e u) (e v) ∧ WalkRowsAgree n v

theorem localWalkMean_map {n : ℕ} {u : U} (h : WalkRowsAgree e next K next' K' n u)
    (f : List V → ℝ) :
    localWalkMean next K n u (fun xs ↦ f (xs.map e)) =
      localWalkMean next' K' n (e u) f := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    obtain ⟨steps, h⟩ := h
    simp only [localWalkMean, List.map_cons, ← steps, sum_map]
    exact sum_congr rfl (fun v hv ↦ by
      rw [(h v hv).1, ih (h v hv).2 (fun xs ↦ f (e u :: xs))])

private theorem arcSafe_map (A : Finset U) (xs ys : List U) :
    ArcSafe (A.map e) (xs.map e) (ys.map e) ↔ ArcSafe A xs ys := by
  have atImage (xs : List U) (t : ℕ) (z : U) :
      (xs.map e)[t]? = some (e z) ↔ xs[t]? = some z := by
    simp only [List.getElem?_map]
    cases xs[t]? <;> simp [e.injective.eq_iff]
  have preimage (xs : List U) (t : ℕ) (z : V) (h : (xs.map e)[t]? = some z) :
      ∃ w, xs[t]? = some w ∧ e w = z := by
    simpa [List.getElem?_map, Option.map_eq_some_iff] using h
  have memOfMap {w : U} (h : e w ∈ A.map e) : w ∈ A := by simpa using h
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t z pos hit mem
      exact h.1 t (e z) pos ((atImage xs t z).2 hit) (mem_map_of_mem e mem)
    · intro t z pos hit mem
      exact h.2.1 t (e z) pos ((atImage ys t z).2 hit) (mem_map_of_mem e mem)
    · intro b c z hit meet
      exact h.2.2 b c (e z) ((atImage xs b z).2 hit) ((atImage ys c z).2 meet)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t z pos hit mem
      obtain ⟨w, hw, rfl⟩ := preimage xs t z hit
      exact h.1 t w pos hw (memOfMap mem)
    · intro t z pos hit mem
      obtain ⟨w, hw, rfl⟩ := preimage ys t z hit
      exact h.2.1 t w pos hw (memOfMap mem)
    · intro b c z hit meet
      obtain ⟨w, hw, rfl⟩ := preimage xs b z hit
      exact h.2.2 b c w hw ((atImage ys c w).1 meet)

/-- A matching chart transports the exact joint escape mass, including equality of
vertices between the two traces and membership in the forbidden component. -/
theorem localArcMean_map (A : Finset U) {k : ℕ} {u v : U}
    (hu : WalkRowsAgree e next K next' K' k u) (hv : WalkRowsAgree e next K next' K' k v) :
    (localWalkMean next K k u (fun xs ↦
      localWalkMean next K k v (fun ys ↦ eventIndicator (ArcSafe A xs ys)))) =
    localWalkMean next' K' k (e u) (fun xs ↦
      localWalkMean next' K' k (e v) (fun ys ↦ eventIndicator (ArcSafe (A.map e) xs ys))) := by
  rw [← localWalkMean_map e next K next' K' hu]
  simp_rw [← localWalkMean_map e next K next' K' hv, arcSafe_map]

/-- A fixed chart can be used on the finite-graph side for any longer pair of traces:
its exact horizon-`k` mass is the window event in `arc_window_mass_le_full_add`. -/
theorem localArcMean_eq_window {W : Type*} [Fintype W] (d : U ↪ W)
    (nextW : W → Finset W) (KW : Matrix W W ℝ)
    (outside : ∀ u v, v ∉ nextW u → KW u v = 0)
    (row : ∀ u, ∑ v, KW u v = 1) (A : Finset U) {k n m : ℕ} {u v : U}
    (hu : WalkRowsAgree d next K nextW KW k u)
    (hv : WalkRowsAgree d next K nextW KW k v) (hn : k ≤ n) (hm : k ≤ m) :
    (localWalkMean next K k u (fun xs ↦
      localWalkMean next K k v (fun ys ↦ eventIndicator (ArcSafe A xs ys)))) =
    twoWalkMean KW n m (d u) (d v)
      (fun xs ys ↦ eventIndicator (ArcWindowSafe (A.map d) k xs ys)) := by
  rw [localArcMean_map d next K nextW KW A hu hv, arcWindowMean_eq_truncated KW row _ _ _ hn hm]
  simp only [localWalkMean_eq_walkMean nextW KW outside, twoWalkMean]

end Chart

/-- Transfer the exact escape mass from the limit to longer lazy walks on a finite
graph, given a chart matching both graphs through the window. A uniform positive
lower bound on the left can therefore be used unchanged on every matching graph. -/
theorem escapeMass_eq_finiteWindow {U V W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (H : SimpleGraph W) [DecidableRel H.Adj] (D : ℕ)
    (e : U ↪ V) (d : U ↪ W) (next : U → Finset U) (K : Matrix U U ℝ)
    (A : Finset U) {u v : U} {k n m : ℕ}
    (hu : WalkRowsAgree e next K (lazySuccessors G) (localLazyKernel G D) k u)
    (hv : WalkRowsAgree e next K (lazySuccessors G) (localLazyKernel G D) k v)
    (du : WalkRowsAgree d next K (lazySuccessors H) (localLazyKernel H D) k u)
    (dv : WalkRowsAgree d next K (lazySuccessors H) (localLazyKernel H D) k v)
    (hn : k ≤ n) (hm : k ≤ m) :
    escapeMass G D (A.map e) (e u) (e v) k =
      twoWalkMean (lazyKernel H D) n m (d u) (d v)
        (fun xs ys ↦ eventIndicator (ArcWindowSafe (A.map d) k xs ys)) := by
  have law := localLazyKernel_eq_lazyKernel H D
  have row : ∀ u, ∑ v, localLazyKernel H D u v = 1 := by
    rw [law]
    exact lazyKernel_row H D
  have source := localArcMean_map e next K _ _ A hu hv
  have target := localArcMean_eq_window next K d _ _ (localLazyKernel_zero_outside H D)
    row A du dv hn hm
  rw [law] at target
  exact source.symm.trans target

section RootedBall

private theorem edist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V}
    {o u v : V} (edge : G.Adj u v) : G.edist o v ≤ G.edist o u + 1 :=
  (G.edist_triangle (u := o) (v := u) (w := v)).trans_eq
    (congrArg (G.edist o u + ·) (edist_eq_one_iff_adj.mpr edge))

section SingleWalk

variable {V : Type*} {next : V → Finset V} {K : Matrix V V ℝ}

private theorem localWalkMean_mono_on_traces (nonneg : ∀ u v, 0 ≤ K u v)
    {R : V → V → Prop} (valid : ∀ u v, v ∈ next u → R u v)
    {n : ℕ} {u : V} {f g : List V → ℝ}
    (bound : ∀ xs, xs.length = n + 1 → xs.head? = some u → xs.IsChain R → f xs ≤ g xs) :
    localWalkMean next K n u f ≤ localWalkMean next K n u g := by
  induction n generalizing u f g with
  | zero => exact bound [u] rfl rfl (by simp)
  | succ n ih =>
    exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
      (ih fun xs len head chain ↦ bound (u :: xs) (by simp [len]) rfl
        (chain.cons' fun w hw ↦ (Option.some.inj (head.symm.trans hw)) ▸ valid u v hv))
      (nonneg u v)

private theorem localWalkMean_const (row : ∀ u, ∑ v ∈ next u, K u v = 1)
    (n : ℕ) (u : V) (a : ℝ) :
    localWalkMean next K n u (fun _ ↦ a) = a := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [localWalkMean, ih, ← sum_mul, row, one_mul]

private theorem localWalkMean_add (n : ℕ) (u : V) (f g : List V → ℝ) :
    localWalkMean next K n u (fun xs ↦ f xs + g xs) =
      localWalkMean next K n u f + localWalkMean next K n u g := by
  induction n generalizing u f g with
  | zero => rfl
  | succ n ih => simp only [localWalkMean, ih, mul_add, sum_add_distrib]

private theorem localWalkMean_sum {ι : Type*} (n : ℕ) (u : V) (s : Finset ι)
    (f : ι → List V → ℝ) :
    localWalkMean next K n u (fun xs ↦ ∑ i ∈ s, f i xs) =
      ∑ i ∈ s, localWalkMean next K n u (f i) := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    simp only [localWalkMean, ih, mul_sum]
    exact sum_comm

private theorem localWalkMean_vertex_truncate (row : ∀ u, ∑ v ∈ next u, K u v = 1)
    {n t : ℕ} (ht : t ≤ n) (u z : V) :
    localWalkMean next K n u (fun xs ↦ eventIndicator (xs[t]? = some z)) =
      localWalkMean next K t u (fun xs ↦ eventIndicator (xs[t]? = some z)) := by
  induction n generalizing t u with
  | zero => rw [Nat.eq_zero_of_le_zero ht]
  | succ n ih =>
    cases t with
    | zero => simp [localWalkMean, localWalkMean_const row, ← sum_mul, row]
    | succ t => simp only [localWalkMean, List.getElem?_cons_succ, ih (Nat.le_of_succ_le_succ ht)]

private theorem indicator_ge_zero (p : Prop) : 0 ≤ eventIndicator p := by
  by_cases h : p <;> simp [eventIndicator, h]

private theorem localLazyKernel_row (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (D : ℕ) (u : V) : ∑ v ∈ lazySuccessors G u, localLazyKernel G D u v = 1 := by
  have absent : u ∉ G.neighborFinset u := by simp
  rw [lazySuccessors, sum_insert absent]
  have off : ∀ v ∈ G.neighborFinset u, localLazyKernel G D u v = 1 / (2 * (D : ℝ)) := by
    intro v hv
    have adj : G.Adj u v := by simpa using hv
    simp [localLazyKernel, adj, adj.ne]
  rw [sum_congr rfl off, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  simp [localLazyKernel]

private theorem localLazyKernel_nonneg (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) (u v : V) :
    0 ≤ localLazyKernel G D u v := by
  by_cases eq : u = v
  · subst v
    simp only [localLazyKernel, G.irrefl, if_false, add_zero, if_true]
    have hd : (0 : ℝ) < D := by exact_mod_cast dpos
    have hcap : (G.degree u : ℝ) ≤ D := by exact_mod_cast cap u
    rw [sub_nonneg, mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · simp [localLazyKernel, eq, apply_ite (LE.le (0 : ℝ))]

private theorem edist_le_of_lazyTrace {G : SimpleGraph V} {u z : V} {t : ℕ} {xs : List V}
    (head : xs.head? = some u) (chain : xs.IsChain fun a b ↦ a = b ∨ G.Adj a b)
    (hit : xs[t]? = some z) : G.edist u z ≤ (t : ENat) := by
  induction t generalizing xs u with
  | zero =>
    cases xs with
    | nil => simp at head
    | cons a xs => simp at head hit; simp [← head, ← hit]
  | succ t ih =>
    cases xs with
    | nil => simp at head
    | cons a xs =>
      cases xs with
      | nil => simp at hit
      | cons b xs =>
        simp only [List.head?_cons, Option.some.injEq] at head
        subst a
        obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
        have first : G.edist u b ≤ 1 := by
          rcases step with rfl | edge
          · simp
          · exact (edist_eq_one_iff_adj.mpr edge).le
        have tail := ih rfl rest (by simpa only [List.getElem?_cons_succ] using hit)
        simpa only [Nat.cast_succ, add_comm] using
          (G.edist_triangle (u := u) (v := b) (w := z)).trans (add_le_add first tail)

variable (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

/-- The probability of avoiding `A` at times `1` through `n`; the initial
vertex is allowed to belong to `A`. -/
noncomputable def singleWalkAvoidMass (D : ℕ) (A : Finset V) (u : V) (n : ℕ) : ℝ :=
  localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
    (fun xs ↦ eventIndicator (∀ z ∈ xs.tail, z ∉ A))

/-- The single-trace avoidance test is the positive-time test in `ArcSafe`. -/
theorem singleWalkAvoidMass_eq_positiveTime (D : ℕ) (A : Finset V) (u : V) (n : ℕ) :
    singleWalkAvoidMass G D A u n =
      localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
        (fun xs ↦ eventIndicator (∀ t z, 0 < t → xs[t]? = some z → z ∉ A)) := by
  unfold singleWalkAvoidMass
  congr 1
  funext xs
  congr 1
  apply propext
  cases xs with
  | nil => simp
  | cons a xs =>
    constructor
    · intro safe t z pos hit
      cases t with
      | zero => omega
      | succ t =>
        rw [List.getElem?_cons_succ] at hit
        exact safe z (List.mem_of_getElem? hit)
    · intro safe z hz
      change z ∈ xs at hz
      obtain ⟨t, ht, eq⟩ := List.mem_iff_getElem.mp hz
      apply safe (t + 1) z (by omega)
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem ht, eq]

open private geometric_tail_le from Erdos64.ExpanderExactCycles

/-- The mass of hitting a finite forbidden set at a positive time, by any
horizon, is bounded by the heat-kernel tail starting at distance `R`. -/
theorem singleWalkHitMass_le {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) (u : V) (R n : ℕ) (far : ∀ z ∈ A, (R : ENat) ≤ G.edist u z) :
    1 - singleWalkAvoidMass G D A u n ≤ (A.card : ℝ) * (ρ ^ R / (1 - ρ)) := by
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
    _ ≤ ∑ z ∈ A, ∑ t ∈ range (n + 1), if R ≤ t then ρ ^ t else 0 := by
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
      exact sum_le_sum fun _ _ ↦ geometric_tail_le ρ hn hlt (n + 1) R

private theorem singleWalkAvoidMass_step {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) (A : Finset V) {u v : V} (edge : G.Adj u v)
    (out : v ∉ A) (n : ℕ) :
    (1 / (2 * (D : ℝ))) * singleWalkAvoidMass G D A v n ≤
      singleWalkAvoidMass G D A u (n + 1) := by
  have valid a b (_ : b ∈ lazySuccessors G a) : True := trivial
  have entry : v ∈ lazySuccessors G u := by simp [lazySuccessors, edge]
  have weight : localLazyKernel G D u v = 1 / (2 * (D : ℝ)) := by
    simp [localLazyKernel, edge, edge.ne]
  unfold singleWalkAvoidMass
  rw [localWalkMean]
  refine le_trans ?_ (single_le_sum (f := fun w ↦ localLazyKernel G D u w *
    localWalkMean (lazySuccessors G) (localLazyKernel G D) n w
      (fun xs ↦ eventIndicator (∀ z ∈ (u :: xs).tail, z ∉ A))) (fun w _ ↦ ?_) entry)
  · dsimp only
    rw [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    intro xs _ head _
    cases xs with
    | nil => simp at head
    | cons a xs =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst a
      change eventIndicator (∀ z ∈ xs, z ∉ A) ≤ eventIndicator (∀ z ∈ v :: xs, z ∉ A)
      have eq : (∀ z ∈ v :: xs, z ∉ A) ↔ (∀ z ∈ xs, z ∉ A) := by simp [out]
      rw [propext eq]
  · refine mul_nonneg (localLazyKernel_nonneg G dpos cap u w) ?_
    rw [← localWalkMean_const (localLazyKernel_row G D) n w 0]
    exact localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
      (fun _ _ _ _ ↦ indicator_ge_zero _)

private theorem singleWalkAvoidMass_of_prefix {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) (A : Finset V) {u v : V} (p : G.Walk u v)
    (avoid : ∀ z ∈ p.support.tail, z ∉ A) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (tail : ∀ n, q ≤ singleWalkAvoidMass G D A v n) (n : ℕ) :
    (1 / (2 * (D : ℝ))) ^ p.length * q ≤ singleWalkAvoidMass G D A u n := by
  induction p generalizing n with
  | nil => simpa using tail n
  | @cons u w v edge p ih =>
    have out : w ∉ A := avoid w (by simp)
    have rest : ∀ z ∈ p.support.tail, z ∉ A :=
      fun z hz ↦ avoid z (by simpa using List.mem_of_mem_tail hz)
    cases n with
    | zero =>
      have hd : (1 : ℝ) ≤ D := by exact_mod_cast dpos
      have hw : (1 : ℝ) / (2 * D) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      simpa [singleWalkAvoidMass, localWalkMean, eventIndicator] using
        (mul_le_of_le_one_left hq (pow_le_one₀ (by positivity) hw)).trans hq'
    | succ n =>
      rw [Walk.length_cons, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih rest tail n) (by positivity)).trans
        (singleWalkAvoidMass_step G dpos cap A edge out n)

/-- A finite route avoiding the forbidden set after its initial vertex gives a
positive, horizon-independent escape bound once its endpoint is sufficiently far away. -/
theorem exists_pos_singleWalkAvoidMass_of_walk {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) {u v : V} (p : G.Walk u v)
    (avoid : ∀ z ∈ p.support.tail, z ∉ A) (R : ℕ)
    (far : ∀ z ∈ A, (R : ENat) ≤ G.edist v z)
    (small : (A.card : ℝ) * (ρ ^ R / (1 - ρ)) ≤ 1 / 2) :
    ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D A u n := by
  have hd : (0 : ℝ) < D := by exact_mod_cast dpos
  refine ⟨(1 / (2 * (D : ℝ))) ^ p.length * (1 / 2), by positivity, ?_⟩
  apply singleWalkAvoidMass_of_prefix G dpos cap A p avoid (by norm_num) (by norm_num)
  intro n
  have hit := singleWalkHitMass_le G dpos cap hn hlt heat A v R n far
  linarith

/-- Local finiteness makes every ball finite, even in a disconnected graph. -/
private theorem finite_rootedBall (u : V) (r : ℕ) : (rootedBall G u r).Finite := by
  induction r generalizing u with
  | zero =>
    apply (Set.finite_singleton u).subset
    intro z hz
    have h : G.edist u z = 0 := le_antisymm hz (zero_le _)
    exact Set.mem_singleton_iff.mpr (edist_eq_zero_iff.mp h).symm
  | succ r ih =>
    have finite : (⋃ v ∈ lazySuccessors G u, rootedBall G v r).Finite :=
      (lazySuccessors G u).finite_toSet.biUnion fun v _ ↦ ih v
    apply finite.subset
    intro z hz
    have bound : G.edist u z ≤ ((r + 1 : ℕ) : ENat) := hz
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.coe_ne_top _) bound)
    cases p with
    | nil => exact Set.mem_iUnion₂.mpr ⟨u, by simp [lazySuccessors], by simp [rootedBall]⟩
    | @cons u v z adj p =>
      rw [← hp, Walk.length_cons, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at bound
      have succLe : p.length + 1 ≤ r + 1 := by exact_mod_cast bound
      have len : p.length ≤ r := Nat.le_of_succ_le_succ succLe
      exact Set.mem_iUnion₂.mpr ⟨v, by simp [lazySuccessors, adj],
        p.edist_le.trans (by exact_mod_cast len)⟩

/-- If an infinite set of endpoints is reachable by routes avoiding `A` at
positive times, choose one outside all radius-`R` balls around `A`, then follow
its route to obtain a uniform positive escape bound. In particular, this
applies when such a route enters an infinite component of the graph off `A`. -/
theorem exists_pos_singleWalkAvoidMass_of_infinite_reachable {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) (u : V)
    (many : Set.Infinite {v | ∃ p : G.Walk u v, ∀ z ∈ p.support.tail, z ∉ A}) :
    ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D A u n := by
  have limit := ((tendsto_pow_atTop_nhds_zero_of_lt_one hn hlt).div_const (1 - ρ)).const_mul
    (A.card : ℝ)
  rw [zero_div, mul_zero] at limit
  obtain ⟨R, hR⟩ := ((tendsto_order.1 limit).2 (1 / 2) (by norm_num)).exists
  have finite : (⋃ z ∈ A, rootedBall G z R).Finite :=
    A.finite_toSet.biUnion fun z _ ↦ finite_rootedBall G z R
  obtain ⟨v, ⟨p, avoid⟩, outside⟩ := many.exists_notMem_finite finite
  refine exists_pos_singleWalkAvoidMass_of_walk G dpos cap hn hlt heat A p avoid R ?_ hR.le
  intro z hz
  have beyond : ¬ G.edist z v ≤ (R : ENat) :=
    fun h ↦ outside (Set.mem_iUnion₂.mpr ⟨z, hz, h⟩)
  rw [G.edist_comm]
  exact (lt_of_not_ge beyond).le

/-- A route entering an infinite component outside the forbidden set produces
a positive probability of avoiding that set at all positive times, expressed
as one bound valid for every finite horizon. -/
theorem exists_pos_singleWalkAvoidMass_of_infinite_component {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) {u : V} (v : {z : V | z ∉ A}) (p : G.Walk u v)
    (avoid : ∀ z ∈ p.support.tail, z ∉ A)
    (infinite : Set.Infinite {w | (G.induce {z | z ∉ A}).Reachable v w}) :
    ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D A u n := by
  apply exists_pos_singleWalkAvoidMass_of_infinite_reachable G dpos cap hn hlt heat A u
  apply (infinite.image Subtype.val_injective.injOn).mono
  rintro _ ⟨w, ⟨q⟩, rfl⟩
  let i := (SimpleGraph.Embedding.induce (G := G) {z | z ∉ A}).toHom
  refine ⟨p.append (q.map i), fun z hz ↦ ?_⟩
  rcases (p.mem_tail_support_append_iff _).mp hz with hz | hz
  · exact avoid z hz
  · have mapped := List.mem_of_mem_tail hz
    rw [Walk.support_map, List.mem_map] at mapped
    obtain ⟨x, _, rfl⟩ := mapped
    exact x.property

end SingleWalk

private theorem walk_in_rootedBall {V : Type*} {G : SimpleGraph V} {o a b : V} {R : ℕ}
    (p : G.Walk a b) (bound : G.edist o a + (p.length : ENat) ≤ (R : ENat))
    (ha : a ∈ rootedBall G o R) (hb : b ∈ rootedBall G o R) :
    ∃ q : (G.induce (rootedBall G o R)).Walk ⟨a, ha⟩ ⟨b, hb⟩,
      q.map (SimpleGraph.Embedding.induce (rootedBall G o R)).toHom = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a v b edge p ih =>
    have step : G.edist o v + (p.length : ENat) ≤ (R : ENat) := by
      calc
        _ ≤ (G.edist o a + 1) + (p.length : ENat) :=
          add_le_add_right (edist_le_add_one_of_adj edge) _
        _ ≤ _ := by simpa [Walk.length_cons, Nat.cast_succ, add_assoc, add_comm, add_left_comm]
          using bound
    have hv : v ∈ rootedBall G o R :=
      (le_add_of_nonneg_right (zero_le (p.length : ENat))).trans step
    obtain ⟨q, hq⟩ := ih step hv hb
    have edge' : (G.induce (rootedBall G o R)).Adj ⟨a, ha⟩ ⟨v, hv⟩ := edge
    exact ⟨.cons edge' q, by simp [Walk.map_cons, hq]⟩

/-- Inducing on a rooted ball preserves distances from its root. -/
theorem rootedBall_edist {V : Type*} (G : SimpleGraph V) (o : V) (R : ℕ)
    (u : rootedBall G o R) :
    (G.induce (rootedBall G o R)).edist ⟨o, by simp [rootedBall]⟩ u = G.edist o u := by
  let F := G.induce (rootedBall G o R)
  let a : rootedBall G o R := ⟨o, by simp [rootedBall]⟩
  have ne : G.edist o u ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top R) u.property
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top ne
  have bound : G.edist o o + (p.length : ENat) ≤ (R : ENat) := by
    simpa only [edist_self, zero_add, hp] using u.property
  obtain ⟨q, hqMap⟩ := walk_in_rootedBall p bound a.property u.property
  have hq : q.length = p.length := by simpa using congrArg Walk.length hqMap
  have le : F.edist a u ≤ G.edist o u := q.edist_le.trans_eq (hq ▸ hp)
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top ne le)
  have lower := (w.map (SimpleGraph.Embedding.induce (rootedBall G o R)).toHom).edist_le
  rw [Walk.length_map, hw] at lower
  exact le_antisymm le lower

private theorem rootedBallIso_edist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o : V} {o' : W} {R : ℕ}
    (e : G.induce (rootedBall G o R) ≃g H.induce (rootedBall H o' R))
    (root : (e ⟨o, by simp [rootedBall]⟩ : W) = o')
    (u : rootedBall G o R) :
    H.edist o' (e u) ≤ G.edist o u := by
  have ne : G.edist o u ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top R) u.property
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top ne
  have bound : G.edist o o + (p.length : ENat) ≤ (R : ENat) := by
    simpa only [edist_self, zero_add, hp] using u.property
  obtain ⟨q, hqMap⟩ := walk_in_rootedBall p bound (by simp [rootedBall]) u.property
  have hq : q.length = p.length := by simpa using congrArg Walk.length hqMap
  let f := (SimpleGraph.Embedding.induce (rootedBall H o' R)).comp e.toEmbedding
  have le := (q.map f.toHom).edist_le
  rw [Walk.length_map, hq, hp] at le
  change H.edist (e ⟨o, by simp [rootedBall]⟩ : W) (e u) ≤ G.edist o u at le
  rwa [root] at le

private theorem walkRowsAgree_of_embedding {U W : Type*} {F : SimpleGraph U}
    {H : SimpleGraph W} [∀ u, Fintype (F.neighborSet u)] [∀ w, Fintype (H.neighborSet w)]
    (f : F ↪g H) (D R : ℕ) (o : W)
    (complete : ∀ u, H.edist o (f u) < (R : ENat) →
      ∀ w, H.Adj (f u) w → ∃ v, f v = w)
    (k : ℕ) (u : U) (room : H.edist o (f u) + (k : ENat) ≤ (R : ENat)) :
    WalkRowsAgree f.toEmbedding (lazySuccessors F) (localLazyKernel F D)
      (lazySuccessors H) (localLazyKernel H D) k u := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    have one : H.edist o (f u) + 1 ≤ (R : ENat) := by
      exact (add_le_add_left (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) _).trans room
    have interior : H.edist o (f u) < (R : ENat) := by
      have le : H.edist o (f u) ≤ (R : ENat) :=
        (le_add_of_nonneg_right (zero_le (1 : ENat))).trans one
      exact (ENat.add_one_le_iff (ne_top_of_le_ne_top (ENat.coe_ne_top R) le)).mp one
    have neighbors : (F.neighborFinset u).map f.toEmbedding = H.neighborFinset (f u) := by
      ext w
      simp only [Finset.mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨v, adj, rfl⟩
        exact f.map_adj_iff.mpr adj
      · intro adj
        obtain ⟨v, rfl⟩ := complete u interior w adj
        exact ⟨v, f.map_adj_iff.mp adj, rfl⟩
    have degree : F.degree u = H.degree (f u) := by
      simpa only [Finset.card_map, card_neighborFinset_eq_degree] using congrArg Finset.card neighbors
    refine ⟨by simp only [lazySuccessors, Finset.map_insert, neighbors]; rfl, ?_⟩
    intro v hv
    have mapped : H.Adj (f u) (f v) ↔ F.Adj u v := f.map_adj_iff
    have eq : f u = f v ↔ u = v := f.toEmbedding.injective.eq_iff
    refine ⟨?_, ih v ?_⟩
    · change localLazyKernel F D u v = localLazyKernel H D (f u) (f v)
      simp only [localLazyKernel, mapped, eq, degree]
    · have nextDist : H.edist o (f v) ≤ H.edist o (f u) + 1 := by
        rcases (show v = u ∨ F.Adj u v from by simpa [lazySuccessors] using hv) with rfl | adj
        · exact le_add_of_nonneg_right (zero_le _)
        · exact edist_le_add_one_of_adj (mapped.mpr adj)
      calc
        _ ≤ (H.edist o (f u) + 1) + (k : ENat) := add_le_add_right nextDist _
        _ ≤ _ := by simpa [Nat.cast_succ, add_assoc, add_comm, add_left_comm] using room

private noncomputable def induceNeighborFintype {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] (s : Set V) (u : s) :
    Fintype ((G.induce s).neighborSet u) :=
  Fintype.ofInjective ((SimpleGraph.Embedding.induce s).mapNeighborSet u)
    ((SimpleGraph.Embedding.induce s).mapNeighborSet u).injective

/-- The two embeddings of a rooted ball, into the original graph and via the
rooted isomorphism into the other graph, agree with the full lazy rows for `k`
steps. There is no degree hypothesis on the outermost sphere. -/
theorem walkRowsAgree_of_rootedBallIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [∀ u, Fintype (G.neighborSet u)] [∀ u, Fintype (H.neighborSet u)]
    {o : V} {o' : W} {R : ℕ}
    (e : G.induce (rootedBall G o R) ≃g H.induce (rootedBall H o' R))
    (root : (e ⟨o, by simp [rootedBall]⟩ : W) = o')
    (D k : ℕ) (u : rootedBall G o R) (room : G.edist o u + (k : ENat) ≤ (R : ENat)) :
    letI := induceNeighborFintype G (rootedBall G o R)
    WalkRowsAgree (Function.Embedding.subtype (rootedBall G o R))
      (lazySuccessors (G.induce (rootedBall G o R)))
      (localLazyKernel (G.induce (rootedBall G o R)) D)
      (lazySuccessors G) (localLazyKernel G D) k u ∧
    WalkRowsAgree (e.toEquiv.toEmbedding.trans (Function.Embedding.subtype (rootedBall H o' R)))
      (lazySuccessors (G.induce (rootedBall G o R)))
      (localLazyKernel (G.induce (rootedBall G o R)) D)
      (lazySuccessors H) (localLazyKernel H D) k u := by
  letI := induceNeighborFintype G (rootedBall G o R)
  constructor
  · apply walkRowsAgree_of_embedding (SimpleGraph.Embedding.induce (rootedBall G o R)) D R o
      _ k u room
    intro a ha w adj
    have hw : w ∈ rootedBall G o R := (edist_le_add_one_of_adj adj).trans
      ((ENat.add_one_le_iff (ne_top_of_lt ha)).mpr ha)
    exact ⟨⟨w, hw⟩, rfl⟩
  · let f := (SimpleGraph.Embedding.induce (rootedBall H o' R)).comp e.toEmbedding
    apply walkRowsAgree_of_embedding f D R o' _ k u
      ((add_le_add_right (rootedBallIso_edist_le e root u) _).trans room)
    intro a ha w adj
    have hw : w ∈ rootedBall H o' R := (edist_le_add_one_of_adj adj).trans
      ((ENat.add_one_le_iff (ne_top_of_lt ha)).mpr ha)
    exact ⟨e.symm ⟨w, hw⟩, congrArg Subtype.val (RelIso.apply_symm_apply e ⟨w, hw⟩)⟩

/-- A rooted ball with room for both `k`-step walks determines the exact finite
window mass, including the original-graph holding weights. -/
theorem escapeMass_eq_finiteWindow_of_rootedBallIso {V W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (H : SimpleGraph W) [DecidableRel H.Adj] {o : V} {o' : W} {R : ℕ}
    (e : G.induce (rootedBall G o R) ≃g H.induce (rootedBall H o' R))
    (root : (e ⟨o, by simp [rootedBall]⟩ : W) = o') (D : ℕ)
    (A : Finset (rootedBall G o R)) {u v : rootedBall G o R} {k n m : ℕ}
    (hu : G.edist o u + (k : ENat) ≤ (R : ENat))
    (hv : G.edist o v + (k : ENat) ≤ (R : ENat)) (hn : k ≤ n) (hm : k ≤ m) :
    let src := Function.Embedding.subtype (rootedBall G o R)
    let dst := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype (rootedBall H o' R))
    escapeMass G D (A.map src) u v k =
      twoWalkMean (lazyKernel H D) n m (e u : W) (e v : W)
        (fun xs ys ↦ eventIndicator (ArcWindowSafe (A.map dst) k xs ys)) := by
  obtain ⟨su, du⟩ := walkRowsAgree_of_rootedBallIso G H e root D k u hu
  obtain ⟨sv, dv⟩ := walkRowsAgree_of_rootedBallIso G H e root D k v hv
  exact escapeMass_eq_finiteWindow G H D _ _ _ _ A su sv du dv hn hm

end RootedBall

private theorem localWalkMean_vertex_map {U V : Type*} (e : U ↪ V)
    (next : U → Finset U) (K : Matrix U U ℝ) (next' : V → Finset V) (K' : Matrix V V ℝ)
    {t : ℕ} {u : U} (rows : WalkRowsAgree e next K next' K' t u) (v : U) :
    localWalkMean next K t u (fun xs ↦ eventIndicator (xs[t]? = some v)) =
      localWalkMean next' K' t (e u) (fun xs ↦ eventIndicator (xs[t]? = some (e v))) := by
  rw [← localWalkMean_map e next K next' K' rows]
  congr 1
  funext xs
  simp only [List.getElem?_map]
  cases xs[t]? <;> simp [e.injective.eq_iff]

section TwoWalks

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

/-- Expectation over two independent finite traces of the symmetric lazy walk. -/
noncomputable def localTwoWalkMean (D n m : ℕ) (u v : V) (f : List V → List V → ℝ) : ℝ :=
  localWalkMean (lazySuccessors G) (localLazyKernel G D) n u (fun xs ↦
    localWalkMean (lazySuccessors G) (localLazyKernel G D) m v (f xs))

private theorem localTwoWalkMean_map {U : Type*} (F : SimpleGraph U)
    [∀ u, Fintype (F.neighborSet u)] (e : U ↪ V) {D n m : ℕ} {u v : U}
    (left : WalkRowsAgree e (lazySuccessors F) (localLazyKernel F D)
      (lazySuccessors G) (localLazyKernel G D) n u)
    (right : WalkRowsAgree e (lazySuccessors F) (localLazyKernel F D)
      (lazySuccessors G) (localLazyKernel G D) m v) (f : List V → List V → ℝ) :
    localTwoWalkMean F D n m u v (fun xs ys ↦ f (xs.map e) (ys.map e)) =
      localTwoWalkMean G D n m (e u) (e v) f := by
  unfold localTwoWalkMean
  rw [← localWalkMean_map e _ _ _ _ left]
  simp_rw [← localWalkMean_map e _ _ _ _ right]

/-- For two independent symmetric lazy walks on a connected locally finite
graph, meeting at times `s,t` has mass equal to a single transition at `s+t`.
All these finite traces can be evaluated in one sufficiently large induced ball. -/
theorem localTwoWalkMean_meeting_eq_heat (conn : G.Connected) {D n m s t : ℕ}
    (hs : s ≤ n) (ht : t ≤ m) (u v : V) :
    localTwoWalkMean G D n m u v (fun xs ys ↦
      eventIndicator (∃ z, xs[s]? = some z ∧ ys[t]? = some z)) =
      localWalkMean (lazySuccessors G) (localLazyKernel G D) (s + t) u
        (fun xs ↦ eventIndicator (xs[s + t]? = some v)) := by
  obtain ⟨p⟩ := conn u v
  let R := p.length + n + m
  let S := rootedBall G u R
  let F := G.induce S
  letI : Finite S := finite_rootedBall G u R
  letI : Fintype S := Fintype.ofFinite S
  let a : S := ⟨u, by simp [S, rootedBall]⟩
  let b : S := ⟨v, p.edist_le.trans (by exact_mod_cast (show p.length ≤ R by dsimp [R]; omega))⟩
  let e := Function.Embedding.subtype S
  have rows (w : S) (k : ℕ) (room : G.edist u w + (k : ENat) ≤ (R : ENat)) :
      WalkRowsAgree e (lazySuccessors F) (localLazyKernel F D)
        (lazySuccessors G) (localLazyKernel G D) k w := by
    apply walkRowsAgree_of_embedding (SimpleGraph.Embedding.induce S) D R u _ k w room
    intro x hx z adj
    exact ⟨⟨z, (edist_le_add_one_of_adj adj).trans
      ((ENat.add_one_le_iff (ne_top_of_lt hx)).mpr hx)⟩, rfl⟩
  have left : G.edist u a + (n : ENat) ≤ (R : ENat) := by
    change G.edist u u + (n : ENat) ≤ (R : ENat)
    rw [edist_self, zero_add]
    exact_mod_cast (show n ≤ R by dsimp [R]; omega)
  have right : G.edist u b + (m : ENat) ≤ (R : ENat) := by
    refine (add_le_add_right p.edist_le _).trans ?_
    simpa only [← Nat.cast_add] using
      (show ((p.length + m : ℕ) : ENat) ≤ (R : ENat) by
        exact_mod_cast (show p.length + m ≤ R by dsimp [R]; omega))
  have both : G.edist u a + ((s + t : ℕ) : ENat) ≤ (R : ENat) := by
    change G.edist u u + ((s + t : ℕ) : ENat) ≤ (R : ENat)
    rw [edist_self, zero_add]
    exact_mod_cast (show s + t ≤ R by dsimp [R]; omega)
  have mapped (xs ys : List S) :
      (∃ z, (xs.map e)[s]? = some z ∧ (ys.map e)[t]? = some z) ↔
        ∃ z, xs[s]? = some z ∧ ys[t]? = some z := by
    simp only [List.getElem?_map]
    cases xs[s]? <;> cases ys[t]? <;> simp [e.injective.eq_iff]
  change localTwoWalkMean G D n m (e a) (e b) _ =
    localWalkMean (lazySuccessors G) (localLazyKernel G D) (s + t) (e a)
      (fun xs ↦ eventIndicator (xs[s + t]? = some (e b)))
  calc
    _ = localTwoWalkMean F D n m a b (fun xs ys ↦ eventIndicator
          (∃ z, (xs.map e)[s]? = some z ∧ (ys.map e)[t]? = some z)) :=
      (localTwoWalkMean_map G F e (rows a n left) (rows b m right)
        (fun xs ys ↦ eventIndicator (∃ z, xs[s]? = some z ∧ ys[t]? = some z))).symm
    _ = localWalkMean (lazySuccessors F) (localLazyKernel F D) (s + t) a
        (fun xs ↦ eventIndicator (xs[s + t]? = some b)) := by
      simp_rw [mapped, localTwoWalkMean,
        localWalkMean_eq_walkMean _ _ (localLazyKernel_zero_outside F D)]
      simp only [localLazyKernel_eq_lazyKernel F D]
      change twoWalkMean (lazyKernel F D) n m a b _ = _
      rw [twoWalkMean_meeting _ (lazyKernel_row F D) hs ht,
        meeting_sum_eq_power _ (lazyKernel_symm F D),
        walkMean_vertex _ (lazyKernel_row F D) le_rfl]
    _ = _ := localWalkMean_vertex_map e _ _ _ _ (rows a (s + t) both) b

private theorem localTwoWalkMean_sum {ι : Type*} (D n m : ℕ) (u v : V) (I : Finset ι)
    (f : ι → List V → List V → ℝ) :
    localTwoWalkMean G D n m u v (fun xs ys ↦ ∑ i ∈ I, f i xs ys) =
      ∑ i ∈ I, localTwoWalkMean G D n m u v (f i) := by
  simp_rw [localTwoWalkMean, localWalkMean_sum]

open private geometric_tail_le from Erdos64.ExpanderExactCycles

private theorem late_power_sum_le {ρ : ℝ} (nonneg : 0 ≤ ρ) (ltOne : ρ < 1) (n m k : ℕ) :
    (∑ s ∈ range (n + 1), ∑ t ∈ range (m + 1), if k < s ∨ k < t then ρ ^ (s + t) else 0)
      ≤ 2 * (ρ ^ (k + 1) / (1 - ρ)) * (1 / (1 - ρ)) := by
  let a := ρ ^ (k + 1) / (1 - ρ)
  let b := (1 : ℝ) / (1 - ρ)
  have tail (l : ℕ) : (∑ i ∈ range (l + 1), if k < i then ρ ^ i else 0) ≤ a :=
    geometric_tail_le ρ nonneg ltOne (l + 1) (k + 1)
  have whole (l : ℕ) : (∑ i ∈ range (l + 1), ρ ^ i) ≤ b := by
    simpa [b] using geometric_tail_le ρ nonneg ltOne (l + 1) 0
  have apos : 0 ≤ a := div_nonneg (pow_nonneg nonneg _) (sub_nonneg.mpr ltOne.le)
  have wholeNonneg (l : ℕ) : 0 ≤ ∑ i ∈ range (l + 1), ρ ^ i :=
    sum_nonneg (fun _ _ ↦ pow_nonneg nonneg _)
  have rightNonneg : 0 ≤ ∑ i ∈ range (m + 1), if k < i then ρ ^ i else 0 := by
    apply sum_nonneg
    intro i _
    split <;> positivity
  calc
    _ ≤ ∑ s ∈ range (n + 1), ∑ t ∈ range (m + 1),
        ((if k < s then ρ ^ s else 0) * ρ ^ t + ρ ^ s * (if k < t then ρ ^ t else 0)) := by
      apply sum_le_sum
      intro s _
      apply sum_le_sum
      intro t _
      have nn := mul_nonneg (pow_nonneg nonneg s) (pow_nonneg nonneg t)
      by_cases hs : k < s <;> by_cases ht : k < t <;> (simp [hs, ht, pow_add]; try linarith)
    _ = (∑ s ∈ range (n + 1), if k < s then ρ ^ s else 0) * (∑ t ∈ range (m + 1), ρ ^ t) +
        (∑ s ∈ range (n + 1), ρ ^ s) * (∑ t ∈ range (m + 1), if k < t then ρ ^ t else 0) := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
    _ ≤ _ := by
      have h₁ := mul_le_mul (tail n) (whole m) (wholeNonneg m) apos
      have h₂ := mul_le_mul (whole n) (tail m) rightNonneg ((wholeNonneg n).trans (whole n))
      change _ ≤ 2 * a * b
      linarith [mul_comm a b]

/-- Uniform in the two finite horizons: the probability of a meeting with
at least one time strictly after `k` is bounded by a geometric tail. Time zero
of the other walk is included. -/
theorem localTwoWalkMean_late_meeting_le (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (nonneg : 0 ≤ ρ) (ltOne : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (n m k : ℕ) (u v : V) :
    localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      (∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) ≤
      2 * (ρ ^ (k + 1) / (1 - ρ)) * (1 / (1 - ρ)) := by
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
  refine le_trans ?_ (late_power_sum_le nonneg ltOne n m k)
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

/-- The cutoff can be chosen before the starting vertices and the two walk
horizons: the late meeting probability is then smaller than `ε`. -/
theorem localTwoWalkMean_late_meeting_eventually_lt (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (nonneg : 0 ≤ ρ) (ltOne : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n m u v,
      localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
        (∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) < ε := by
  have limit := ((((tendsto_pow_atTop_nhds_zero_of_lt_one nonneg ltOne).mul_const ρ).div_const
    (1 - ρ)).const_mul 2).mul_const (1 / (1 - ρ))
  rw [zero_mul, zero_div, mul_zero, zero_mul] at limit
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 limit).2 ε positive)
  refine ⟨K, fun k hk n m u v ↦
    (localTwoWalkMean_late_meeting_le G conn dpos cap nonneg ltOne heat n m k u v).trans_lt ?_⟩
  simpa only [pow_succ] using hK k hk

end TwoWalks

section EscapeWindow

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

open private returnCount returnCount_one arcWindowSafe_take from Erdos64.ExpanderWalkWindows
open private geometric_tail_le from Erdos64.ExpanderExactCycles

private def LateReturn (A : Finset V) (k : ℕ) (xs : List V) : Prop :=
  ∃ t z, k < t ∧ xs[t]? = some z ∧ z ∈ A

private def LateMeeting (k : ℕ) (xs ys : List V) : Prop :=
  ∃ (s t : ℕ) (z : V), (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z

private theorem lateReturnMean_le {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {ρ : ℝ} (nonneg : 0 ≤ ρ) (ltOne : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) (k n : ℕ) (u : V) :
    localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
      (fun xs ↦ eventIndicator (LateReturn A k xs)) ≤ (A.card : ℝ) * (ρ ^ (k + 1) / (1 - ρ)) := by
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
    _ ≤ ∑ t ∈ range (n + 1), ∑ _ ∈ A, if k < t then ρ ^ t else 0 := by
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
      exact mul_le_mul_of_nonneg_left (geometric_tail_le ρ nonneg ltOne (n + 1) (k + 1))
        (by positivity)

private theorem localWalkMean_take {V : Type*} {next : V → Finset V} {K : Matrix V V ℝ}
    (row : ∀ u, ∑ v ∈ next u, K u v = 1) {k n : ℕ} (h : k ≤ n) (u : V) (f : List V → ℝ) :
    localWalkMean next K n u (fun xs ↦ f (xs.take (k + 1))) = localWalkMean next K k u f := by
  induction k generalizing n u f with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [localWalkMean, localWalkMean_const row, ← sum_mul, row]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [localWalkMean, List.take_succ_cons]
      exact sum_congr rfl fun v _ ↦ congrArg (K u v * ·)
        (ih (Nat.le_of_succ_le_succ h) v (fun xs ↦ f (u :: xs)))

private theorem localTwoWalkMean_mono_lengths {D n m : ℕ} {u v : V}
    (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) {f g : List V → List V → ℝ}
    (le : ∀ xs ys, xs.length = n + 1 → ys.length = m + 1 → f xs ys ≤ g xs ys) :
    localTwoWalkMean G D n m u v f ≤ localTwoWalkMean G D n m u v g := by
  have valid a b (_ : b ∈ lazySuccessors G a) : True := trivial
  unfold localTwoWalkMean
  exact localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    fun xs hx _ _ ↦ localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
      fun ys hy _ _ ↦ le xs ys hx hy

/-- Testing only the first `k` steps in longer independent traces has exactly
the mass of the full avoidance test on two `k`-step traces. -/
theorem localArcWindowMean_eq_escapeMass {D k n m : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) (A : Finset V) (u v : V) (hn : k ≤ n) (hm : k ≤ m) :
    localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys)) =
      escapeMass G D A u v k := by
  have full (xs ys : List V) (hx : xs.length = k + 1) (hy : ys.length = k + 1) :
      ArcWindowSafe A k xs ys ↔ ArcSafe A xs ys := by
    have time {zs : List V} {j : ℕ} {z : V} (len : zs.length = k + 1) (hit : zs[j]? = some z) :
        j ≤ k := by
      have ht := (List.getElem?_eq_some_iff.mp hit).1
      omega
    exact ⟨fun h ↦ ⟨fun t z pos hit ↦ h.1 t z pos (time hx hit) hit,
        fun t z pos hit ↦ h.2.1 t z pos (time hy hit) hit,
        fun s t z hit eq ↦ h.2.2 s t z (time hx hit) (time hy eq) hit eq⟩,
      fun h ↦ ⟨fun t z pos _ ↦ h.1 t z pos, fun t z pos _ ↦ h.2.1 t z pos,
        fun s t z _ _ ↦ h.2.2 s t z⟩⟩
  calc
    _ = localTwoWalkMean G D n m u v (fun xs ys ↦
        eventIndicator (ArcWindowSafe A k (xs.take (k + 1)) (ys.take (k + 1)))) := by
      simp_rw [arcWindowSafe_take]
    _ = localTwoWalkMean G D k k u v (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys)) := by
      unfold localTwoWalkMean
      trans localWalkMean (lazySuccessors G) (localLazyKernel G D) n u (fun xs ↦
        localWalkMean (lazySuccessors G) (localLazyKernel G D) k v
          (fun ys ↦ eventIndicator (ArcWindowSafe A k (xs.take (k + 1)) ys)))
      · congr 1
        funext xs
        exact localWalkMean_take (localLazyKernel_row G D) hm v
          (fun ys ↦ eventIndicator (ArcWindowSafe A k (xs.take (k + 1)) ys))
      · exact localWalkMean_take (localLazyKernel_row G D) hn u (fun xs ↦
          localWalkMean (lazySuccessors G) (localLazyKernel G D) k v
            (fun ys ↦ eventIndicator (ArcWindowSafe A k xs ys)))
    _ = _ := by
      change _ = localTwoWalkMean G D k k u v (fun xs ys ↦ eventIndicator (ArcSafe A xs ys))
      apply le_antisymm <;> apply localTwoWalkMean_mono_lengths G dpos cap <;>
        intro xs ys hx hy <;> rw [full xs ys hx hy]

private theorem window_indicator_le_events (A : Finset V) (k : ℕ) (xs ys : List V) :
    eventIndicator (ArcWindowSafe A k xs ys) ≤
      eventIndicator (ArcSafe A xs ys) + eventIndicator (LateReturn A k xs) +
        eventIndicator (LateReturn A k ys) + eventIndicator (LateMeeting k xs ys) := by
  have nn := indicator_ge_zero
  by_cases window : ArcWindowSafe A k xs ys
  · by_cases safe : ArcSafe A xs ys
    · rw [eventIndicator, if_pos window, show eventIndicator (ArcSafe A xs ys) = 1 from
        if_pos safe]
      linarith [nn (LateReturn A k xs), nn (LateReturn A k ys), nn (LateMeeting k xs ys)]
    · have fails : LateReturn A k xs ∨ LateReturn A k ys ∨ LateMeeting k xs ys := by
        by_contra h
        push_neg at h
        apply safe
        refine ⟨?_, ?_, ?_⟩
        · intro t z pos hit mem
          by_cases ht : t ≤ k
          · exact window.1 t z pos ht hit mem
          · exact h.1 ⟨t, z, Nat.lt_of_not_ge ht, hit, mem⟩
        · intro t z pos hit mem
          by_cases ht : t ≤ k
          · exact window.2.1 t z pos ht hit mem
          · exact h.2.1 ⟨t, z, Nat.lt_of_not_ge ht, hit, mem⟩
        · intro s t z hx hy
          by_cases hs : s ≤ k
          · by_cases ht : t ≤ k
            · exact window.2.2 s t z hs ht hx hy
            · exact h.2.2 ⟨s, t, z, Or.inr (Nat.lt_of_not_ge ht), hx, hy⟩
          · exact h.2.2 ⟨s, t, z, Or.inl (Nat.lt_of_not_ge hs), hx, hy⟩
      rw [show eventIndicator (ArcWindowSafe A k xs ys) = 1 from if_pos window]
      rcases fails with hx | hy | hm
      · rw [show eventIndicator (LateReturn A k xs) = 1 from if_pos hx]
        linarith [nn (ArcSafe A xs ys), nn (LateReturn A k ys), nn (LateMeeting k xs ys)]
      · rw [show eventIndicator (LateReturn A k ys) = 1 from if_pos hy]
        linarith [nn (ArcSafe A xs ys), nn (LateReturn A k xs), nn (LateMeeting k xs ys)]
      · rw [show eventIndicator (LateMeeting k xs ys) = 1 from if_pos hm]
        linarith [nn (ArcSafe A xs ys), nn (LateReturn A k xs), nn (LateReturn A k ys)]
  · rw [show eventIndicator (ArcWindowSafe A k xs ys) = 0 from if_neg window]
    linarith [nn (ArcSafe A xs ys), nn (LateReturn A k xs), nn (LateReturn A k ys),
      nn (LateMeeting k xs ys)]

private theorem localTwoWalkMean_add (D n m : ℕ) (u v : V) (f g : List V → List V → ℝ) :
    localTwoWalkMean G D n m u v (fun xs ys ↦ f xs ys + g xs ys) =
      localTwoWalkMean G D n m u v f + localTwoWalkMean G D n m u v g := by
  simp_rw [localTwoWalkMean, localWalkMean_add]

/-- The joint escape mass at cutoff `k` loses at most the two late-return costs
and the late-meeting cost upon extension to any horizons `n,m ≥ k`. -/
theorem escapeMass_le_full_add (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (nonneg : 0 ≤ ρ) (ltOne : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) (u v : V) {k n m : ℕ} (hn : k ≤ n) (hm : k ≤ m) :
    escapeMass G D A u v k ≤
      localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator (ArcSafe A xs ys)) +
        (2 * (A.card : ℝ) * (ρ ^ (k + 1) / (1 - ρ)) +
          2 * (ρ ^ (k + 1) / (1 - ρ)) * (1 / (1 - ρ))) := by
  have window := localTwoWalkMean_mono_lengths G (n := n) (m := m) (u := u) (v := v)
    dpos cap (fun xs ys _ _ ↦ window_indicator_le_events A k xs ys)
  simp only [localTwoWalkMean_add, localArcWindowMean_eq_escapeMass G dpos cap A u v hn hm]
    at window
  have left : localTwoWalkMean G D n m u v (fun xs _ ↦ eventIndicator (LateReturn A k xs)) =
      localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
        (fun xs ↦ eventIndicator (LateReturn A k xs)) := by
    simp only [localTwoWalkMean, localWalkMean_const (localLazyKernel_row G D)]
  have right : localTwoWalkMean G D n m u v (fun _ ys ↦ eventIndicator (LateReturn A k ys)) =
      localWalkMean (lazySuccessors G) (localLazyKernel G D) m v
        (fun ys ↦ eventIndicator (LateReturn A k ys)) := by
    simp only [localTwoWalkMean, localWalkMean_const (localLazyKernel_row G D)]
  rw [left, right] at window
  have hx := lateReturnMean_le G dpos cap nonneg ltOne heat A k n u
  have hy := lateReturnMean_le G dpos cap nonneg ltOne heat A k m v
  have hxy : localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator (LateMeeting k xs ys)) ≤
      2 * (ρ ^ (k + 1) / (1 - ρ)) * (1 / (1 - ρ)) :=
    localTwoWalkMean_late_meeting_le G conn dpos cap nonneg ltOne heat n m k u v
  linarith only [window, hx, hy, hxy]

/-- Extending the two walks can only decrease their joint avoidance mass. -/
theorem escapeMass_antitone {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (A : Finset V) (u v : V) : Antitone (escapeMass G D A u v) := by
  intro k n hkn
  rw [← localArcWindowMean_eq_escapeMass G dpos cap A u v hkn hkn]
  change localTwoWalkMean G D n n u v (fun xs ys ↦ eventIndicator (ArcSafe A xs ys)) ≤ _
  apply localTwoWalkMean_mono_lengths G dpos cap
  intro xs ys _ _
  change eventIndicator (ArcSafe A xs ys) ≤ eventIndicator (ArcWindowSafe A k xs ys)
  by_cases safe : ArcSafe A xs ys
  · have window : ArcWindowSafe A k xs ys :=
      ⟨fun t z pos _ ↦ safe.1 t z pos, fun t z pos _ ↦ safe.2.1 t z pos,
        fun s t z _ _ ↦ safe.2.2 s t z⟩
    rw [show eventIndicator (ArcSafe A xs ys) = 1 from if_pos safe,
      show eventIndicator (ArcWindowSafe A k xs ys) = 1 from if_pos window]
  · rw [show eventIndicator (ArcSafe A xs ys) = 0 from if_neg safe]
    exact indicator_ge_zero _

/-- A single cutoff whose escape mass exceeds the extension loss certifies
simultaneous escape, with the excess as a lower bound at every horizon. -/
theorem simultaneousEscape_of_window (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (nonneg : 0 ≤ ρ) (ltOne : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) (u v : V) (k : ℕ)
    (window : 2 * (A.card : ℝ) * (ρ ^ (k + 1) / (1 - ρ)) +
        2 * (ρ ^ (k + 1) / (1 - ρ)) * (1 / (1 - ρ)) < escapeMass G D A u v k) :
    SimultaneousEscape G D A u v := by
  let loss := 2 * (A.card : ℝ) * (ρ ^ (k + 1) / (1 - ρ)) +
    2 * (ρ ^ (k + 1) / (1 - ρ)) * (1 / (1 - ρ))
  refine ⟨escapeMass G D A u v k - loss, sub_pos.mpr window, fun n ↦ ?_⟩
  rcases le_total k n with long | short
  · exact sub_le_iff_le_add.mpr (escapeMass_le_full_add G conn dpos cap nonneg ltOne heat
      A u v long long)
  · have denom : 0 ≤ 1 - ρ := sub_nonneg.mpr ltOne.le
    have lossNonneg : 0 ≤ loss := by dsimp [loss]; positivity
    exact (sub_le_self _ lossNonneg).trans (escapeMass_antitone G dpos cap A u v short)

end EscapeWindow

/-- Matching rooted balls determine the time-`t` transition probability to any
vertex in the ball, provided the walk from `u` fits through time `t`. -/
theorem localWalkMean_vertex_eq_power_of_rootedBallIso
    {V W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (H : SimpleGraph W) [DecidableRel H.Adj] {o : V} {o' : W} {R : ℕ}
    (e : G.induce (rootedBall G o R) ≃g H.induce (rootedBall H o' R))
    (root : (e ⟨o, by simp [rootedBall]⟩ : W) = o') (D t : ℕ)
    (u v : rootedBall G o R) (room : G.edist o u + (t : ENat) ≤ (R : ENat)) :
    localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
        (fun xs ↦ eventIndicator (xs[t]? = some (v : V))) =
      (lazyKernel H D ^ t) (e u) (e v) := by
  obtain ⟨source, target⟩ := walkRowsAgree_of_rootedBallIso G H e root D t u room
  calc
    _ = localWalkMean (lazySuccessors H) (localLazyKernel H D) t (e u)
        (fun xs ↦ eventIndicator (xs[t]? = some (e v : W))) :=
      (localWalkMean_vertex_map _ _ _ _ _ source v).symm.trans
        (localWalkMean_vertex_map _ _ _ _ _ target v)
    _ = _ := by
      rw [localWalkMean_eq_walkMean _ _ (localLazyKernel_zero_outside H D),
        localLazyKernel_eq_lazyKernel H D]
      exact walkMean_vertex _ (lazyKernel_row H D) le_rfl (e u) (e v)

open Filter Topology in
/-- The pointwise exponential heat-kernel bound required by `EscapeArcTarget`
passes to a connected rooted local limit of finite uniform edge expanders. -/
theorem RootedLocallyConverges.heatKernel_le
    {V : Type*} {W : ℕ → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V}
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] (root : ∀ i, W i)
    (converges : RootedLocallyConverges G o H root) (connected : G.Connected)
    (orders : Tendsto (fun i ↦ Fintype.card (W i)) atTop atTop)
    {D : ℕ} {h : ℝ} (positive : 0 < D) (hpos : 0 < h)
    (cap : ∀ i u, (H i).degree u ≤ D)
    (expands : ∀ i (S : Finset (W i)), 2 * S.card ≤ Fintype.card (W i) →
      h * (S.card : ℝ) ≤ (cutEdges (H i) (S : Set (W i))).ncard)
    (t : ℕ) (u v : V) :
    localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ mixingRate D h ^ t := by
  obtain ⟨p⟩ := connected o u
  obtain ⟨q⟩ := connected o v
  let R := max (p.length + t) q.length
  have room : G.edist o u + (t : ENat) ≤ (R : ENat) := by
    calc
      _ ≤ ((p.length + t : ℕ) : ENat) := by
        simpa only [Nat.cast_add] using add_le_add_right p.edist_le (t : ENat)
      _ ≤ _ := by exact_mod_cast le_max_left (p.length + t) q.length
  have hu : u ∈ rootedBall G o R :=
    (le_add_of_nonneg_right (zero_le (t : ENat))).trans room
  have hv : v ∈ rootedBall G o R := q.edist_le.trans (by
    exact_mod_cast le_max_right (p.length + t) q.length)
  obtain ⟨N, matchBall⟩ := converges R
  have sizeReal : Tendsto (fun i ↦ (Fintype.card (W i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp orders
  have invSize : Tendsto (fun i ↦ 1 / (Fintype.card (W i) : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp sizeReal
  have const : Tendsto (fun _ : ℕ ↦ mixingRate D h ^ t) atTop (𝓝 (mixingRate D h ^ t)) :=
    tendsto_const_nhds
  have limit : Tendsto (fun i ↦ 1 / (Fintype.card (W i) : ℝ) + mixingRate D h ^ t)
      atTop (𝓝 (mixingRate D h ^ t)) := by
    simpa only [zero_add] using invSize.add const
  apply ge_of_tendsto limit
  filter_upwards [eventually_ge_atTop N] with i hi
  obtain ⟨e, he⟩ := matchBall i hi
  letI : Nonempty (W i) := ⟨root i⟩
  have eq := localWalkMean_vertex_eq_power_of_rootedBallIso G (H i) e he D t
    ⟨u, hu⟩ ⟨v, hv⟩ room
  rw [eq]
  have bound := lazyKernel_pointwise_mixing (H i) positive hpos (cap i) (expands i) t
    (e ⟨u, hu⟩) (e ⟨v, hv⟩)
  linarith [(le_abs_self _).trans bound]

private theorem walk_preserves_membership {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Prop) (closed : ∀ ⦃x y⦄, G.Adj x y → P x → P y)
    (start : P u) : P v := by
  induction p with
  | nil => exact start
  | cons edge rest ih => exact ih (closed edge start)

private theorem finite_shore_exit {V : Type*} [Fintype V] (G : SimpleGraph V)
    (connected : G.Connected) (deleted : ∀ v, (G.induce ({v}ᶜ : Set V)).Connected)
    (S F : Finset V) (small : S.card ≤ 1) (disjoint : Disjoint S F) (nonempty : F.Nonempty)
    (room : F.card + S.card < Fintype.card V) :
    ∃ x ∈ F, ∃ y, y ∉ F ∧ y ∉ S ∧ G.Adj x y := by
  classical
  obtain ⟨x, hx⟩ := nonempty
  have less : (F ∪ S).card < (univ : Finset V).card := by
    simpa using (card_union_le F S).trans_lt room
  obtain ⟨y, _, outside⟩ := exists_mem_notMem_of_card_lt_card less
  have hy : y ∉ F := fun hit ↦ outside (mem_union_left _ hit)
  have hyS : y ∉ S := fun hit ↦ outside (mem_union_right _ hit)
  by_contra noExit
  have closed (a b : V) (edge : G.Adj a b) (ha : a ∈ F) (hbS : b ∉ S) : b ∈ F := by
    by_contra hb
    exact noExit ⟨a, ha, b, hb, hbS, edge⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · obtain ⟨p⟩ := connected x y
    exact hy (walk_preserves_membership p (· ∈ F)
      (fun {a b} edge ha ↦ closed a b edge ha (notMem_empty _)) hx)
  · have singleton : S = {s} := by
      ext z
      exact ⟨fun hz ↦ mem_singleton.mpr (card_le_one.mp small z hz s hs),
        fun hz ↦ (mem_singleton.mp hz).symm ▸ hs⟩
    have x_ne : x ≠ s := fun eq ↦ Finset.disjoint_left.mp disjoint (eq.symm ▸ hs) hx
    have y_ne : y ≠ s := fun eq ↦ hyS (eq.symm ▸ hs)
    let x' : ({s}ᶜ : Set V) := ⟨x, by simpa using x_ne⟩
    let y' : ({s}ᶜ : Set V) := ⟨y, by simpa using y_ne⟩
    obtain ⟨p⟩ := deleted s x' y'
    apply hy
    exact walk_preserves_membership p (fun z ↦ (z : V) ∈ F)
      (fun {a b} edge ha ↦ closed a b edge ha (by
        have hb : (b : V) ≠ s := b.property
        simpa only [singleton, mem_singleton] using hb)) hx

open Filter in
/-- A finite shore in the rooted limit would transfer, together with all its
neighbors, to a finite graph of larger order. Connectivity after a single
deletion rules this out without requiring the limit after deletion to be connected. -/
theorem RootedLocallyConverges.noFiniteShore_one
    {V : Type*} {W : ℕ → Type*} [∀ i, Fintype (W i)]
    (G : SimpleGraph V) {o : V} (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)
    (converges : RootedLocallyConverges G o H root) (connected : G.Connected)
    (orders : Tendsto (fun i ↦ Fintype.card (W i)) atTop atTop)
    (finiteConnected : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (W i))).Connected) :
    NoFiniteShore G 1 := by
  classical
  intro S F small disjoint nonempty
  let R := (S ∪ F).sup (fun x ↦ (G.edist o x).toNat) + 1
  have interior (x : V) (hx : x ∈ S ∪ F) : G.edist o x < (R : ENat) := by
    rw [← ENat.coe_toNat (edist_ne_top_iff_reachable.mpr (connected o x))]
    exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := fun z ↦ (G.edist o z).toNat) hx)
  obtain ⟨N, matchBall⟩ := converges R
  have large : ∀ᶠ i in atTop, F.card + S.card + 1 ≤ Fintype.card (W i) :=
    tendsto_atTop.mp orders _
  obtain ⟨i, hi, size⟩ := ((eventually_ge_atTop N).and large).exists
  obtain ⟨e, he⟩ := matchBall i hi
  let dst := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype (rootedBall (H i) (root i) R))
  let image (A : Finset V) := (A.subtype (· ∈ rootedBall G o R)).map dst
  have memImage (A : Finset V) (x : rootedBall G o R) : dst x ∈ image A ↔ (x : V) ∈ A := by
    simp [image]
  have cardImage (A : Finset V) (sub : A ⊆ S ∪ F) : (image A).card = A.card := by
    have lift : (A.subtype (· ∈ rootedBall G o R)).map (Function.Embedding.subtype _) = A :=
      subtype_map_of_mem (fun x hx ↦ (interior x (sub hx)).le)
    simpa only [image, card_map] using congrArg Finset.card lift
  have sizeS := cardImage S (fun _ hx ↦ mem_union_left _ hx)
  have sizeF := cardImage F (fun _ hx ↦ mem_union_right _ hx)
  have sep : Disjoint (image S) (image F) := by
    apply Finset.disjoint_left.mpr
    intro z hz hF
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    exact Finset.disjoint_left.mp disjoint ((memImage S x).mp hz) ((memImage F x).mp hF)
  have nonemptyImage : (image F).Nonempty := card_pos.mp (sizeF.symm ▸ nonempty.card_pos)
  obtain ⟨x', hx', y', hyF, hyS, edge⟩ := finite_shore_exit (H i) (finiteConnected i)
    (deleted i) (image S) (image F) (sizeS ▸ small) sep nonemptyImage (by omega)
  obtain ⟨x, _, rfl⟩ := mem_map.mp hx'
  have hx : (x : V) ∈ F := (memImage F x).mp hx'
  have inner' : (H i).edist (root i) (e x) < (R : ENat) :=
    (rootedBallIso_edist_le e he x).trans_lt (interior x (mem_union_right _ hx))
  have hyBall : y' ∈ rootedBall (H i) (root i) R :=
    (edist_le_add_one_of_adj edge).trans ((ENat.add_one_le_iff (ne_top_of_lt inner')).mpr inner')
  let y := e.symm ⟨y', hyBall⟩
  have imageY : dst y = y' := congrArg Subtype.val (RelIso.apply_symm_apply e ⟨y', hyBall⟩)
  have adj : G.Adj (x : V) (y : V) := by
    apply e.map_adj_iff.mp
    change (H i).Adj (dst x) (dst y)
    rwa [imageY]
  exact ⟨x, hx, y, fun h ↦ hyF (imageY ▸ (memImage F y).mpr h),
    fun h ↦ hyS (imageY ▸ (memImage S y).mpr h), adj⟩

section TwoVertexShore

variable {V : Type*} {G : SimpleGraph V} {B : Finset V} {x y : V}

/-- A nonempty finite component off the two roots. Every edge leaving the
component ends at one of the roots. -/
structure IsTwoVertexShore (G : SimpleGraph V) (B : Finset V) (x y : V) : Prop where
  roots_ne : x ≠ y
  left_outside : x ∉ B
  right_outside : y ∉ B
  connected : (G.induce (B : Set V)).Connected
  boundary : ∀ ⦃a b⦄, a ∈ B → b ∉ B → G.Adj a b → b = x ∨ b = y

/-- If a finite shore first appears at a cut of size two, one of its
components is a finite two-vertex shore. -/
theorem exists_twoVertexShore_of_not_noFiniteShore_two
    (noShore : NoFiniteShore G 1) (failure : ¬ NoFiniteShore G 2) :
    ∃ B x y, IsTwoVertexShore G B x y := by
  classical
  simp only [NoFiniteShore, not_forall] at failure
  obtain ⟨S, F, small, disjoint, nonempty, noExit⟩ := failure
  have two : S.card = 2 := by
    by_contra h
    exact noExit (noShore S F (by omega) disjoint nonempty)
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp two
  obtain ⟨a, ha⟩ := nonempty
  let H := (G.induce (F : Set V)).spanningCoe
  let K := H.connectedComponentMk a
  have haK : a ∈ K.supp := (ConnectedComponent.mem_supp_iff K a).mpr rfl
  have sub : K.supp ⊆ (F : Set V) := by
    intro b hb
    obtain ⟨p⟩ := K.reachable_of_mem_supp haK hb
    apply walk_preserves_membership p (· ∈ F) _ ha
    intro u v adj _
    obtain ⟨_, w, _, _, rfl⟩ := (SimpleGraph.map_adj (Function.Embedding.subtype _) _ u v).mp adj
    exact w.property
  let finite := F.finite_toSet.subset sub
  let B := finite.toFinset
  have eq : (B : Set V) = K.supp := finite.coe_toFinset
  have subB : B ⊆ F := fun _ hw ↦ sub (eq ▸ hw)
  refine ⟨B, x, y, hxy, ?_, ?_, ?_, ?_⟩
  · exact fun hx ↦ Finset.disjoint_left.mp disjoint (by simp) (subB hx)
  · exact fun hy ↦ Finset.disjoint_left.mp disjoint (by simp) (subB hy)
  · rw [eq]
    exact K.connected_toSimpleGraph.mono
      (fun _ _ adj ↦ spanningCoe_induce_le G (F : Set V) adj)
  · intro u v hu hv adj
    by_cases hvF : v ∈ F
    · have e : H.Adj u v :=
        (SimpleGraph.map_adj (Function.Embedding.subtype _) _ u v).mpr
          ⟨⟨u, subB hu⟩, ⟨v, hvF⟩, adj, rfl, rfl⟩
      have hvK : v ∈ K.supp := K.mem_supp_of_adj_mem_supp (eq ▸ hu) e
      exact (hv (show v ∈ (B : Set V) from eq.symm ▸ hvK)).elim
    · by_contra h
      exact noExit ⟨u, subB hu, v, hvF, by simpa using h, adj⟩

/-- Without finite one-vertex shores, each root has a neighbor in the shore. -/
theorem IsTwoVertexShore.adjacent_roots (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) :
    (∃ a ∈ B, G.Adj a x) ∧ (∃ b ∈ B, G.Adj b y) := by
  have nonempty : B.Nonempty := Set.nonempty_coe_sort.mp shore.connected.nonempty
  have exit (r : V) (out : r ∉ B) : ∃ a ∈ B, ∃ b, b ∉ B ∧ b ≠ r ∧ G.Adj a b := by
    have disjoint : Disjoint ({r} : Finset V) B := Finset.disjoint_singleton_left.mpr out
    simpa only [mem_singleton] using noShore {r} B (by simp) disjoint nonempty
  constructor
  · obtain ⟨a, ha, b, hb, hby, e⟩ := exit y shore.right_outside
    exact ⟨a, ha, (shore.boundary ha hb e).resolve_right hby ▸ e⟩
  · obtain ⟨a, ha, b, hb, hbx, e⟩ := exit x shore.left_outside
    exact ⟨a, ha, (shore.boundary ha hb e).resolve_left hbx ▸ e⟩

/-- Every neighbor in the ambient graph of a vertex of `B` is in `B` or is a root. -/
theorem IsTwoVertexShore.neighborSet_subset (shore : IsTwoVertexShore G B x y)
    {a : V} (ha : a ∈ B) :
    G.neighborSet a ⊆ (↑(insert x (insert y B)) : Set V) := by
  intro b adj
  by_cases hb : b ∈ B
  · simp [hb]
  · rcases shore.boundary ha hb adj with rfl | rfl <;> simp

/-- The original induced graph, before adding the root edge, preserves the
ambient degree of every shore vertex. -/
theorem IsTwoVertexShore.degree_induce_eq (shore : IsTwoVertexShore G B x y)
    [∀ a, Fintype (G.neighborSet a)] (a : (↑(insert x (insert y B)) : Set V))
    (ha : (a : V) ∈ B) :
    (G.induce (↑(insert x (insert y B)) : Set V)).degree a = G.degree (a : V) := by
  let i := (SimpleGraph.Embedding.induce (G := G)
    (↑(insert x (insert y B)) : Set V)).mapNeighborSet a
  have onto : Function.Surjective i := by
    intro b
    exact ⟨⟨⟨b, shore.neighborSet_subset ha b.property⟩, b.property⟩, rfl⟩
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective i ⟨i.injective, onto⟩)

/-- An ambient minimum degree of three gives the non-root degree condition in
the original induced shore graph used for the two-root path problem. -/
theorem IsTwoVertexShore.min_degree_three (shore : IsTwoVertexShore G B x y)
    [∀ a, Fintype (G.neighborSet a)] (minDegree : ∀ a, 3 ≤ G.degree a)
    (a : (↑(insert x (insert y B)) : Set V)) (hx : (a : V) ≠ x) (hy : (a : V) ≠ y) :
    3 ≤ (G.induce (↑(insert x (insert y B)) : Set V)).degree a := by
  have ha : (a : V) ∈ B := by simpa [hx, hy] using a.property
  exact (shore.degree_induce_eq a ha).symm ▸ minDegree (a : V)

/-- The original induced shore with its two roots, completed by their edge. -/
def twoShoreCompletion (G : SimpleGraph V) (B : Finset V) (x y : V) :
    SimpleGraph (↑(insert x (insert y B)) : Set V) :=
  G.induce (↑(insert x (insert y B)) : Set V) ⊔
    SimpleGraph.edge ⟨x, by simp⟩ ⟨y, by simp⟩

private theorem IsTwoVertexShore.completion_connected_off (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (S : Finset V) (small : S.card ≤ 1) :
    ((twoShoreCompletion G B x y).induce
      {a : (↑(insert x (insert y B)) : Set V) | (a : V) ∉ S}).Connected := by
  classical
  let C : Finset V := insert x (insert y B)
  let H := twoShoreCompletion G B x y
  let T := {w : (C : Set V) | (w : V) ∉ S}
  let J := H.induce T
  let a : (C : Set V) := ⟨x, by simp [C]⟩
  let b : (C : Set V) := ⟨y, by simp [C]⟩
  have ab : H.Adj a b := by
    change (G.induce (C : Set V) ⊔ SimpleGraph.edge a b).Adj a b
    exact Or.inr ((SimpleGraph.edge_adj ..).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, fun eq ↦ shore.roots_ne (congrArg Subtype.val eq)⟩)
  obtain ⟨root, reachRoots⟩ : ∃ root : T,
      ∀ w : T, w.val.val = x ∨ w.val.val = y → J.Reachable root w := by
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun h ↦ shore.roots_ne (card_le_one.mp small x hx y h)
      refine ⟨⟨b, hy⟩, fun w hw ↦ ?_⟩
      have eq : w.val.val = y := hw.resolve_left (fun h ↦ w.property (h.symm ▸ hx))
      have same : (⟨b, hy⟩ : T) = w := Subtype.ext (Subtype.ext eq.symm)
      rw [same]
    · refine ⟨⟨a, hx⟩, fun w hw ↦ ?_⟩
      rcases hw with h | h
      · have same : (⟨a, hx⟩ : T) = w := Subtype.ext (Subtype.ext h.symm)
        rw [same]
      · exact (show J.Adj ⟨a, hx⟩ w from
          show H.Adj a w.val from (Subtype.ext h.symm : b = w.val) ▸ ab).reachable
  apply (connected_iff_exists_forall_reachable J).mpr
  refine ⟨root, fun w ↦ ?_⟩
  by_contra notReach
  let F := C.filter fun z ↦ ∃ t : T, t.val.val = z ∧ ¬ J.Reachable root t
  have contained (z : V) (hz : z ∈ F) :
      ∃ t : T, t.val.val = z ∧ ¬ J.Reachable root t := (mem_filter.mp hz).2
  have disjoint : Disjoint S F := Finset.disjoint_left.mpr fun z hz hzF ↦ by
    obtain ⟨t, rfl, _⟩ := contained z hzF
    exact t.property hz
  have nonempty : F.Nonempty := ⟨w.val.val, mem_filter.mpr ⟨w.val.property, w, rfl, notReach⟩⟩
  obtain ⟨u, hu, v, hv, hvS, e⟩ := noShore S F small disjoint nonempty
  obtain ⟨t, rfl, ht⟩ := contained u hu
  have huB : t.val.val ∈ B := by
    rcases (show t.val.val = x ∨ t.val.val = y ∨ t.val.val ∈ B from
      by simpa [C] using t.val.property) with hx | hy | hB
    · exact (ht (reachRoots t (Or.inl hx))).elim
    · exact (ht (reachRoots t (Or.inr hy))).elim
    · exact hB
  have hvC : v ∈ C := by
    by_cases hB : v ∈ B
    · simp [C, hB]
    · rcases shore.boundary huB hB e with rfl | rfl <;> simp [C]
  let q : T := ⟨⟨v, hvC⟩, hvS⟩
  have reaches : J.Reachable root q := by
    by_contra h
    exact hv (mem_filter.mpr ⟨hvC, q, rfl, h⟩)
  have edge : J.Adj t q := Or.inl e
  exact ht (reaches.trans edge.reachable.symm)

/-- Adding the root edge yields a connected graph on at least three vertices
which stays connected after deletion of any one vertex. -/
theorem IsTwoVertexShore.completion_twoConnected (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) :
    3 ≤ Nat.card (↑(insert x (insert y B)) : Set V) ∧
      (twoShoreCompletion G B x y).Connected ∧
      ∀ z, ((twoShoreCompletion G B x y).induce {z}ᶜ).Connected := by
  classical
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · have h : x ∉ insert y B := by simp [shore.roots_ne, shore.left_outside]
    have nonempty : B.Nonempty := Set.nonempty_coe_sort.mp shore.connected.nonempty
    rw [Nat.card_eq_fintype_card]
    change 3 ≤ Fintype.card ↥(insert x (insert y B))
    rw [Fintype.card_coe, card_insert_of_notMem h,
      card_insert_of_notMem shore.right_outside]
    have := nonempty.card_pos
    omega
  · have off := shore.completion_connected_off noShore ∅ (by simp)
    obtain ⟨r, reach⟩ := (connected_iff_exists_forall_reachable _).mp off
    refine (connected_iff_exists_forall_reachable _).mpr ⟨r.val, fun w ↦ ?_⟩
    exact (reach ⟨w, notMem_empty _⟩).map (SimpleGraph.Embedding.induce _).toHom
  · have eq : ({z}ᶜ : Set (↑(insert x (insert y B)) : Set V)) =
        {w : (↑(insert x (insert y B)) : Set V) | (w : V) ∉ ({(z : V)} : Finset V)} := by
      ext w
      simp [Subtype.ext_iff]
    rw [eq]
    exact shore.completion_connected_off noShore _ (by simp)

end TwoVertexShore

end Erdos64.ExpanderExactCycles
