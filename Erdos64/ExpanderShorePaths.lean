import Erdos64.ExpanderHeatTails
import Mathlib.Combinatorics.Hall.Finite

namespace Erdos64.ExpanderExactCycles

open SimpleGraph

/-- Every finite two-cut component supplies a root-to-root simple path
of length at least two, using only original edges and interior vertices. -/
theorem IsTwoVertexShore.exists_internal_path {V : Type*} {G : SimpleGraph V}
    {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) :
    ∃ p : G.Walk x y, p.IsPath ∧ 2 ≤ p.length ∧
      ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ B := by
  classical
  obtain ⟨⟨a, ha, ax⟩, b, hb, byEdge⟩ := shore.adjacent_roots noShore
  obtain ⟨q⟩ := shore.connected.preconnected (⟨a, ha⟩ : (B : Set V)) ⟨b, hb⟩
  let i := SimpleGraph.Embedding.induce (G := G) (B : Set V)
  let p := q.toPath.val.map i.toHom
  have inside : ∀ z ∈ p.support, z ∈ B := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (Walk.support_map .. ▸ hz)
    exact w.property
  have hx : x ∉ p.support := fun hz ↦ shore.left_outside (inside _ hz)
  have hy : y ∉ p.support := fun hz ↦ shore.right_outside (inside _ hz)
  refine ⟨(p.concat byEdge).cons ax.symm, ?_, by simp, ?_⟩
  · exact (Walk.cons_isPath_iff ..).mpr ⟨(Walk.concat_isPath_iff _).mpr
      ⟨Walk.map_isPath_of_injective i.injective q.toPath.property, hy⟩,
      by simp [Walk.support_concat, hx, shore.roots_ne]⟩
  · intro z hz hzx hzy
    exact inside _ (by simpa [Walk.support_concat, hzx, hzy] using hz)

/-- In the finite two-cut branch, the internal paths must lie in the original
induced graph. Their positive length difference alone generates the required
gcd when it is one or two. Escape is measured in the ambient graph. -/
theorem hasEscapeArcs_of_induced_paths {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] {D s : ℕ} (A : Finset V)
    {u v : (A : Set V)} (short long : (G.induce (A : Set V)).Walk u v)
    (hs : short.IsPath) (hl : long.IsPath) (step : s = 1 ∨ s = 2)
    (lengths : long.length = short.length + s)
    (escape : SimultaneousEscape G D A u.val v.val) : HasEscapeArcs G D := by
  classical
  let i := SimpleGraph.Embedding.induce (G := G) (A : Set V)
  have inside (p : (G.induce (A : Set V)).Walk u v) :
      ∀ z ∈ (p.map i.toHom).support, z ∈ A := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.property
  refine ⟨{s}, Finset.singleton_nonempty _, by simpa using step, ?_⟩
  intro t ht
  obtain rfl := Finset.mem_singleton.mp ht
  exact ⟨by omega, A, u.val, v.val, short.map i.toHom, long.map i.toHom,
    Walk.map_isPath_of_injective i.injective hs, Walk.map_isPath_of_injective i.injective hl,
    inside short, inside long, by simpa using lengths, escape⟩

/-- A two-vertex component has only three possible neighbors for each
interior vertex. Minimum degree forces all of them, realizing increments
of one without any edge between the roots. -/
theorem IsTwoVertexShore.paths_of_card_two {V : Type*} {G : SimpleGraph V}
    [∀ u, Fintype (G.neighborSet u)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (two : B.card = 2)
    (degrees : ∀ u ∈ B, 3 ≤ G.degree u) :
    ∃ p q : G.Walk x y, p.IsPath ∧ q.IsPath ∧ p.length = 2 ∧ q.length = 3 ∧
      ∀ z, z ∈ p.support ∨ z ∈ q.support → z ≠ x → z ≠ y → z ∈ B := by
  classical
  obtain ⟨a, b, ab, rfl⟩ := Finset.card_eq_two.mp two
  have xa : x ≠ a ∧ x ≠ b := by simpa using shore.left_outside
  have ya : y ≠ a ∧ y ≠ b := by simpa using shore.right_outside
  have allEdges (u v : V) (huv : ({u, v} : Finset V) = {a, b}) :
      G.Adj u x ∧ G.Adj u y ∧ G.Adj u v := by
    have hu : u ∈ ({a, b} : Finset V) := huv ▸ (by simp)
    have sub : G.neighborFinset u ⊆ {x, y, v} := by
      intro z hz
      have adj := (G.mem_neighborFinset u _).mp hz
      by_cases inside : z ∈ ({a, b} : Finset V)
      · rw [← huv] at inside
        have zv : z = v := by simpa [adj.ne.symm] using inside
        simp [zv]
      · rcases shore.boundary hu inside adj with rfl | rfl <;> simp
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [card_neighborFinset_eq_degree]
      have h₁ := Finset.card_insert_le x ({y, v} : Finset V)
      have h₂ := Finset.card_insert_le y ({v} : Finset V)
      have h₃ := degrees u hu
      simp only [Finset.card_singleton] at h₂
      omega)
    exact ⟨(G.mem_neighborFinset u _).mp (eq ▸ by simp), (G.mem_neighborFinset u _).mp (eq ▸ by simp),
      (G.mem_neighborFinset u _).mp (eq ▸ by simp)⟩
  obtain ⟨ax, ay, edge⟩ := allEdges a b rfl
  obtain ⟨_, byEdge, _⟩ := allEdges b a (Finset.pair_comm ..)
  let p := Walk.cons ax.symm ay.toWalk
  let q := Walk.cons ax.symm (Walk.cons edge byEdge.toWalk)
  refine ⟨p, q, ?_, ?_, rfl, rfl, ?_⟩
  · simp [p, Adj.toWalk, Walk.cons_isPath_iff, xa.1, ya.1.symm, shore.roots_ne]
  · simp [q, Adj.toWalk, Walk.cons_isPath_iff, xa.1, xa.2, ya.1.symm, ya.2.symm, ab,
      shore.roots_ne]
  · intro z hz hx hy
    simpa [p, q, Adj.toWalk, hx, hy, or_assoc] using hz

/-- After excluding one further vertex, some surviving root reaches
infinitely many endpoints along walks staying outside the entire shore and
both roots at all positive times. This is the single-walk input to the
external two-port argument. -/
theorem IsTwoVertexShore.infinite_external_reach {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (S : Finset V) (small : S.card ≤ 1) :
    ∃ r, (r = x ∨ r = y) ∧ r ∉ S ∧
      Set.Infinite {v | ∃ p : G.Walk r v,
        ∀ z ∈ p.support.tail, z ∉ insert x (insert y (B ∪ S))} := by
  classical
  let A := insert x (insert y (B ∪ S))
  let R (r : V) : Set V := {v | r ∉ S ∧ ∃ p : G.Walk r v, ∀ z ∈ p.support.tail, z ∉ A}
  by_contra fail
  have finite (r : V) (root : r = x ∨ r = y) : (R r).Finite := by
    by_contra inf
    have inf' : (R r).Infinite := inf
    obtain ⟨_, hr, _⟩ := inf'.nonempty
    exact fail ⟨r, root, hr, inf'.mono fun _ h ↦ h.2⟩
  let U := (finite x (Or.inl rfl)).toFinset ∪ (finite y (Or.inr rfl)).toFinset
  let F := (B ∪ U) \ S
  have memU (z : V) : z ∈ U ↔ z ∈ R x ∨ z ∈ R y := by simp [U]
  have rootMem (r : V) (hr : r ∉ S) : r ∈ R r :=
    ⟨hr, .nil, by simp⟩
  have nonempty : F.Nonempty := by
    by_cases h : x ∈ S
    · have hy : y ∉ S := fun h' ↦ shore.roots_ne (Finset.card_le_one.mp small x h y h')
      exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (memU y |>.mpr
        (Or.inr (rootMem y hy))), hy⟩⟩
    · exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (memU x |>.mpr
        (Or.inl (rootMem x h))), h⟩⟩
  obtain ⟨u, hu, v, hv, hvS, edge⟩ := noShore S F small
    (Finset.disjoint_left.mpr fun _ hs hf ↦ (Finset.mem_sdiff.mp hf).2 hs) nonempty
  have outside : v ∉ B ∪ U := fun h ↦ hv (Finset.mem_sdiff.mpr ⟨h, hvS⟩)
  have outB : v ∉ B := fun h ↦ outside (Finset.mem_union_left _ h)
  have outU : v ∉ U := fun h ↦ outside (Finset.mem_union_right _ h)
  have vx : v ≠ x := fun e ↦ outU ((memU v).mpr (Or.inl (e ▸ rootMem v hvS)))
  have vy : v ≠ y := fun e ↦ outU ((memU v).mpr (Or.inr (e ▸ rootMem v hvS)))
  have outA : v ∉ A := by simp [A, vx, vy, outB, hvS]
  have extend (r : V) (h : u ∈ R r) : v ∈ R r := by
    obtain ⟨hr, p, avoid⟩ := h
    refine ⟨hr, p.concat edge, fun z hz ↦ ?_⟩
    rw [Walk.concat_eq_append] at hz
    rcases (p.mem_tail_support_append_iff _).mp hz with old | last
    · exact avoid z old
    · have eq : z = v := by simpa [Adj.toWalk] using last
      exact eq ▸ outA
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hu).1 with h | h
  · exact (shore.boundary h outB edge).elim vx vy
  · exact outU ((memU v).mpr (((memU u).mp h).imp (extend x) (extend y)))

/-- Single-root escape in the finite-shore branch, uniformly over the walk
horizon, with the additional separator included in the forbidden set. -/
theorem IsTwoVertexShore.external_single_escape_of_tail_control {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (S : Finset V) (small : S.card ≤ 1) {D : ℕ}
    (control : WalkTailControl G D) :
    ∃ r, (r = x ∨ r = y) ∧ r ∉ S ∧ ∃ ε > 0, ∀ n,
      ε ≤ singleWalkAvoidMass G D (insert x (insert y (B ∪ S))) r n := by
  obtain ⟨r, root, off, many⟩ := shore.infinite_external_reach noShore S small
  exact ⟨r, root, off, control.escape _ r many⟩

theorem IsTwoVertexShore.external_single_escape {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (S : Finset V) (small : S.card ≤ 1) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ r, (r = x ∨ r = y) ∧ r ∉ S ∧ ∃ ε > 0, ∀ n,
      ε ≤ singleWalkAvoidMass G D (insert x (insert y (B ∪ S))) r n := by
  obtain ⟨r, root, off, many⟩ := shore.infinite_external_reach noShore S small
  exact ⟨r, root, off, exists_pos_singleWalkAvoidMass_of_infinite_reachable G
    dpos cap hn hlt heat _ r many⟩

open private localTwoWalkMean_add localTwoWalkMean_mono_lengths localWalkMean_const
  localLazyKernel_row from Erdos64.ExpanderEscapeArcs

private theorem localWalkMean_mul_right {V : Type*} (next : V → Finset V)
    (K : Matrix V V ℝ) (n : ℕ) (u : V) (f : List V → ℝ) (c : ℝ) :
    localWalkMean next K n u (fun xs ↦ f xs * c) = localWalkMean next K n u f * c := by
  induction n generalizing u f with
  | zero => rfl
  | succ n ih => simp only [localWalkMean, ih, ← mul_assoc, Finset.sum_mul]

/-- Independent traces with uniform single-walk avoidance bounds have a
uniform positive joint mass after late intersections are excluded. -/
theorem uniform_pair_avoidance_cutoff_of_tail_control {V : Type*} {G : SimpleGraph V}
    [∀ u, Fintype (G.neighborSet u)] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D)
    {ε η : ℝ} (ep : 0 < ε) (hp : 0 < η) :
    ∃ k : ℕ, ∀ (A : Finset V) (u v : V),
      (∀ n, ε ≤ singleWalkAvoidMass G D A u n) →
      (∀ m, η ≤ singleWalkAvoidMass G D A v m) →
      ∀ n m, ε * η / 2 ≤ localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      ((∀ z ∈ xs.tail, z ∉ A) ∧ (∀ z ∈ ys.tail, z ∉ A) ∧
       ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) := by
  classical
  obtain ⟨k, tail⟩ := control.meeting (ε * η / 2) (by positivity)
  refine ⟨k, fun A u v left right n m ↦ ?_⟩
  let safe (xs : List V) := ∀ z ∈ xs.tail, z ∉ A
  let late (xs ys : List V) := ∃ s t z, (k < s ∨ k < t) ∧
    xs[s]? = some z ∧ ys[t]? = some z
  let M := localTwoWalkMean G D n m u v
  have product : M (fun xs ys ↦ eventIndicator (safe xs ∧ safe ys)) =
      singleWalkAvoidMass G D A u n * singleWalkAvoidMass G D A v m := by
    unfold M localTwoWalkMean
    change _ = (localWalkMean (lazySuccessors G) (localLazyKernel G D) n u
      (fun xs ↦ eventIndicator (safe xs))) * singleWalkAvoidMass G D A v m
    rw [← localWalkMean_mul_right (lazySuccessors G) (localLazyKernel G D) n u
      (fun xs ↦ eventIndicator (safe xs))]
    congr 1
    funext xs
    by_cases h : safe xs
    · simp only [h, true_and, eventIndicator, if_true, one_mul]
      unfold singleWalkAvoidMass
      congr 1
      funext ys
      by_cases hy : safe ys <;> change _ = eventIndicator (safe ys) <;>
        simp [eventIndicator, hy]
    · simp [h, eventIndicator, localWalkMean_const (localLazyKernel_row G D)]
  have split := localTwoWalkMean_mono_lengths G (n := n) (m := m) (u := u) (v := v) dpos cap
    (f := fun xs ys ↦ eventIndicator (safe xs ∧ safe ys))
    (g := fun xs ys ↦ eventIndicator (safe xs ∧ safe ys ∧ ¬ late xs ys) +
      eventIndicator (late xs ys)) (by
        intro xs ys _ _
        by_cases a : safe xs <;> by_cases b : safe ys <;> by_cases c : late xs ys <;>
          simp [a, b, c, eventIndicator])
  rw [localTwoWalkMean_add] at split
  have lower := mul_le_mul (left n) (right m) hp.le (ep.le.trans (left n))
  change ε * η ≤ singleWalkAvoidMass G D A u n * singleWalkAvoidMass G D A v m at lower
  rw [← product] at lower
  have upper := tail k le_rfl n m u v
  change M (fun xs ys ↦ eventIndicator (late xs ys)) < ε * η / 2 at upper
  change ε * η / 2 ≤ M (fun xs ys ↦ eventIndicator (safe xs ∧ safe ys ∧ ¬ late xs ys))
  dsimp only [M] at *
  linarith

theorem uniform_pair_avoidance_cutoff {V : Type*} {G : SimpleGraph V}
    [∀ u, Fintype (G.neighborSet u)] (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    {ε η : ℝ} (ep : 0 < ε) (hp : 0 < η) :
    ∃ k : ℕ, ∀ (A : Finset V) (u v : V),
      (∀ n, ε ≤ singleWalkAvoidMass G D A u n) →
      (∀ m, η ≤ singleWalkAvoidMass G D A v m) →
      ∀ n m, ε * η / 2 ≤ localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      ((∀ z ∈ xs.tail, z ∉ A) ∧ (∀ z ∈ ys.tail, z ∉ A) ∧
       ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) :=
  uniform_pair_avoidance_cutoff_of_tail_control dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat) ep hp

theorem pair_avoidance_early_intersections_of_tail_control {V : Type*} {G : SimpleGraph V}
    [∀ u, Fintype (G.neighborSet u)] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D)
    (A : Finset V) (u v : V) {ε η : ℝ} (ep : 0 < ε) (hp : 0 < η)
    (left : ∀ n, ε ≤ singleWalkAvoidMass G D A u n)
    (right : ∀ m, η ≤ singleWalkAvoidMass G D A v m) :
    ∃ k : ℕ, ∃ δ > 0, ∀ n m, δ ≤ localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      ((∀ z ∈ xs.tail, z ∉ A) ∧ (∀ z ∈ ys.tail, z ∉ A) ∧
       ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) := by
  obtain ⟨k, bound⟩ := uniform_pair_avoidance_cutoff_of_tail_control dpos cap control ep hp
  exact ⟨k, ε * η / 2, by positivity, bound A u v left right⟩

theorem pair_avoidance_early_intersections {V : Type*} {G : SimpleGraph V}
    [∀ u, Fintype (G.neighborSet u)] (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (A : Finset V) (u v : V) {ε η : ℝ} (ep : 0 < ε) (hp : 0 < η)
    (left : ∀ n, ε ≤ singleWalkAvoidMass G D A u n)
    (right : ∀ m, η ≤ singleWalkAvoidMass G D A v m) :
    ∃ k : ℕ, ∃ δ > 0, ∀ n m, δ ≤ localTwoWalkMean G D n m u v (fun xs ys ↦ eventIndicator
      ((∀ z ∈ xs.tail, z ∉ A) ∧ (∀ z ∈ ys.tail, z ∉ A) ∧
       ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) :=
  pair_avoidance_early_intersections_of_tail_control dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat) A u v ep hp left right

/-- Two independent samples from the surviving root can both avoid the
separator and have every mutual intersection in bounded initial segments.
The cutoff and the positive mass work for all pairs of finite horizons. -/
theorem IsTwoVertexShore.external_pair_early_intersections {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (S : Finset V) (small : S.card ≤ 1) (conn : G.Connected) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ r, (r = x ∨ r = y) ∧ r ∉ S ∧ ∃ k : ℕ, ∃ δ > 0, ∀ n m,
      δ ≤ localTwoWalkMean G D n m r r (fun xs ys ↦ eventIndicator
        ((∀ z ∈ xs.tail, z ∉ insert x (insert y (B ∪ S))) ∧
         (∀ z ∈ ys.tail, z ∉ insert x (insert y (B ∪ S))) ∧
         ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) := by
  obtain ⟨r, root, off, ε, pos, avoid⟩ := shore.external_single_escape noShore S small
    dpos cap hn hlt heat
  exact ⟨r, root, off, pair_avoidance_early_intersections conn dpos cap hn hlt heat _ r r
    pos pos avoid avoid⟩

/-- Taking the other root as the additional forbidden vertex forces the
surviving root. Both designated roots can therefore supply samples whose
only mutual intersections occur in their initial segments. -/
theorem IsTwoVertexShore.both_roots_early_intersections_of_tail_control {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D) :
    ∃ k : ℕ, ∃ δ > 0, ∀ n m, δ ≤ localTwoWalkMean G D n m x y (fun xs ys ↦ eventIndicator
      ((∀ z ∈ xs.tail, z ∉ insert x (insert y B)) ∧
       (∀ z ∈ ys.tail, z ∉ insert x (insert y B)) ∧
       ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) := by
  obtain ⟨u, hu, fu, ε, ep, left⟩ := shore.external_single_escape_of_tail_control noShore {y} (by simp) control
  obtain ⟨v, hv, fv, η, hp, right⟩ := shore.external_single_escape_of_tail_control noShore {x} (by simp) control
  have ux := hu.resolve_right (by simpa using fu)
  have vy := hv.resolve_left (by simpa using fv)
  subst u
  subst v
  apply pair_avoidance_early_intersections_of_tail_control dpos cap control _ x y ep hp
  · simpa [Finset.union_comm] using left
  · simpa [Finset.union_comm, Finset.insert_comm x y] using right

theorem IsTwoVertexShore.both_roots_early_intersections {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (conn : G.Connected) {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ k : ℕ, ∃ δ > 0, ∀ n m, δ ≤ localTwoWalkMean G D n m x y (fun xs ys ↦ eventIndicator
      ((∀ z ∈ xs.tail, z ∉ insert x (insert y B)) ∧
       (∀ z ∈ ys.tail, z ∉ insert x (insert y B)) ∧
       ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) :=
  shore.both_roots_early_intersections_of_tail_control noShore dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat)

/-- Escape past a prescribed finite region along a simple exterior path,
including avoidance of the separator at the starting vertex. -/
private theorem IsTwoVertexShore.path_past_finite {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (W S : Finset V) (small : S.card ≤ 1) :
    ∃ r v, ∃ p : G.Walk r v, (r = x ∨ r = y) ∧ v ∉ W ∧ p.IsPath ∧
      (∀ z ∈ p.support, z ∉ S) ∧
      ∀ z ∈ p.support.tail, z ∉ insert x (insert y B) := by
  classical
  obtain ⟨r, root, off, many⟩ := shore.infinite_external_reach noShore S small
  obtain ⟨v, ⟨w, safe⟩, outside⟩ := many.exists_notMem_finite W.finite_toSet
  let p := w.toPath.val
  have tail (z : V) (hz : z ∈ p.support.tail) : z ∉ insert x (insert y (B ∪ S)) := by
    have simple : p.support.Nodup := w.toPath.property.support_nodup
    rw [p.support_eq_cons] at simple
    have ne : z ≠ r := fun e ↦ (List.nodup_cons.mp simple).1 (e ▸ hz)
    have mem := w.support_toPath_subset (List.mem_of_mem_tail hz)
    rw [w.support_eq_cons] at mem
    exact safe z ((List.mem_cons.mp mem).resolve_left ne)
  refine ⟨r, v, p, root, outside, w.toPath.property, ?_, ?_⟩
  · intro z hz
    rw [p.support_eq_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact off
    · have := tail z hz
      simp only [Finset.mem_insert, Finset.mem_union] at this
      tauto
  · intro z hz
    have := tail z hz
    simp only [Finset.mem_insert, Finset.mem_union] at *
    tauto

/-- For any finite region containing the roots there is a single finite
network of original vertices in which no one vertex separates both roots
from the exterior of the region. The network is fixed before the cut. -/
theorem IsTwoVertexShore.finite_external_network {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (W : Finset V) :
    ∃ F : Finset V, ∀ z : V, ∃ r v, ∃ p : G.Walk r v,
      (r = x ∨ r = y) ∧ v ∉ W ∧ p.IsPath ∧ z ∉ p.support ∧
      (∀ a ∈ p.support, a ∈ F) ∧ ∀ a ∈ p.support.tail, a ∉ insert x (insert y B) := by
  classical
  obtain ⟨r, v, p, root, outside, path, _, ext⟩ :=
    shore.path_past_finite noShore W ∅ (by simp)
  choose r' v' q roots outs paths avoids exts using
    (fun z : V ↦ shore.path_past_finite noShore W {z} (by simp))
  let T := p.support.toFinset
  refine ⟨T ∪ T.biUnion (fun z ↦ (q z).support.toFinset), fun z ↦ ?_⟩
  by_cases hit : z ∈ T
  · refine ⟨r' z, v' z, q z, roots z, outs z, paths z, fun h ↦ avoids z z h (by simp),
      fun a ha ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨z, hit, List.mem_toFinset.mpr ha⟩), exts z⟩
  · exact ⟨r, v, p, root, outside, path, fun h ↦ hit (List.mem_toFinset.mpr h),
      fun a ha ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr ha), ext⟩

private theorem exists_crossing_of_walk {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (U : Finset V) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ i ∈ U, ∃ j ∈ p.support.tail, j ∉ U ∧ G.Adj i j := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a c b edge q ih =>
    by_cases hc : c ∈ U
    · obtain ⟨i, hi, j, hj, out, adj⟩ := ih hc hb
      exact ⟨i, hi, j, List.mem_of_mem_tail hj, out, adj⟩
    · exact ⟨a, ha, c, q.start_mem_support, hc, edge⟩

open scoped Classical in
theorem finite_network_hall {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F W : Finset V} {x y : V} (xy : x ≠ y)
    (network : ∀ z : V, ∃ r v, ∃ p : G.Walk r v, (r = x ∨ r = y) ∧ v ∉ W ∧
      z ∉ p.support ∧ (∀ j ∈ p.support, j ∈ F) ∧ ∀ j ∈ p.support.tail, j ≠ x ∧ j ≠ y) :
    ∀ U ⊆ F ∩ W, U.card ≤
      ((F \ {x, y}).filter fun v ↦ v ∈ U ∨ ∃ u ∈ U, G.Adj u v).card := by
  classical
  intro U sub
  let R : Finset V := {x, y}
  let N := (F \ R).filter fun v ↦ v ∈ U ∨ ∃ u ∈ U, G.Adj u v
  change U.card ≤ N.card
  by_contra! deficient
  let S := (R \ U) ∪ (N \ U)
  have kept : U \ R ⊆ N ∩ U := by
    intro v hv
    obtain ⟨inside, free⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp (sub inside)).1, free⟩, Or.inl inside⟩, inside⟩
  have small : S.card ≤ 1 := by
    have rr : R.card = 2 := by simp [R, xy]
    have h₁ := Finset.card_sdiff_add_card_inter R U
    rw [Finset.inter_comm R U] at h₁
    have h₂ := Finset.card_sdiff_add_card_inter U R
    have h₃ := Finset.card_sdiff_add_card_inter N U
    have h₄ := Finset.card_le_card kept
    have h₅ := Finset.card_union_le (R \ U) (N \ U)
    dsimp only [S]
    omega
  obtain ⟨z, all⟩ : ∃ z, ∀ a ∈ S, a = z := by
    by_cases empty : S = ∅
    · exact ⟨x, by simp [empty]⟩
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    exact ⟨z, fun a ha ↦ Finset.card_le_one.mp small a ha z hz⟩
  obtain ⟨r, v, p, root, out, off, support, tail⟩ := network z
  have avoids (j : V) (hj : j ∈ p.support) : j ∉ S := fun h ↦ off (all j h ▸ hj)
  have rootR : r ∈ R := by simpa [R] using root
  have start : r ∈ U := by
    by_contra h
    exact avoids r p.start_mem_support (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨rootR,h⟩))
  obtain ⟨a, ha, j, hj, hjU, adj⟩ := exists_crossing_of_walk p U start
    (fun h ↦ out (Finset.mem_inter.mp (sub h)).2)
  have hjp := List.mem_of_mem_tail hj
  have exterior := tail j hj
  have hjF := support j hjp
  have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjF, by
    simp [R, exterior.1, exterior.2]⟩, Or.inr ⟨a, ha, adj⟩⟩
  exact avoids j hjp (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjN,hjU⟩))

open scoped Classical in
/-- The fixed finite exterior network satisfies the Hall inequalities for
vertex-disjoint routing. An interior row may stay at its vertex or move
along an edge. Neither root may receive an incoming move. -/
theorem IsTwoVertexShore.external_hall {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (W : Finset V) :
    ∃ F : Finset V, x ∈ F ∧ y ∈ F ∧ Disjoint F B ∧
      ∀ U ⊆ F ∩ W, U.card ≤
        ((F \ {x, y}).filter fun v ↦ v ∈ U ∨ ∃ u ∈ U, G.Adj u v).card := by
  classical
  obtain ⟨H, network⟩ := shore.finite_external_network noShore W
  let F := insert x (insert y (H \ B))
  have dis : Disjoint F B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    simpa [F, hb, show a ≠ x from fun e ↦ shore.left_outside (e ▸ hb),
      show a ≠ y from fun e ↦ shore.right_outside (e ▸ hb)] using ha
  refine ⟨F, by simp [F], by simp [F], dis, finite_network_hall shore.roots_ne ?_⟩
  intro z
  obtain ⟨r,v,p,root,out,path,off,support,tail⟩ := network z
  refine ⟨r,v,p,root,out,off,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp (p.support_eq_cons ▸ hj) with rfl | ht
    · rcases root with rfl | rfl <;> simp [F]
    · have ext := tail j ht
      simp only [Finset.mem_insert, not_or] at ext
      simp [F, support j hj, ext.2.2]
  · intro j hj
    have ext := tail j hj
    simp only [Finset.mem_insert, not_or] at ext
    exact ⟨ext.1, ext.2.1⟩

open scoped Classical in
theorem finite_network_successors {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F W : Finset V} {x y : V}
    (hall : ∀ U ⊆ F ∩ W, U.card ≤
      ((F \ {x, y}).filter fun v ↦ v ∈ U ∨ ∃ u ∈ U, G.Adj u v).card) :
    ∃ f : ↥(F ∩ W) → V, Function.Injective f ∧
      ∀ a, f a ∈ F \ {x, y} ∧ (f a = a.val ∨ G.Adj a.val (f a)) := by
  classical
  let options (a : ↥(F ∩ W)) := (F \ {x, y}).filter fun v ↦ v = a.val ∨ G.Adj a.val v
  obtain ⟨f, inj, good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp
    (by
      intro T
      let U := T.image Subtype.val
      have sub : U ⊆ F ∩ W := by
        intro a ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact i.property
      have card : U.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
      rw [← card]
      apply (hall U sub).trans
      apply Finset.card_le_card
      intro z hz
      obtain ⟨inF, h⟩ := Finset.mem_filter.mp hz
      rcases h with inside | ⟨a, ha, adj⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp inside
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨inF, Or.inl rfl⟩⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨inF, Or.inr adj⟩⟩)
  exact ⟨f, inj, fun a ↦ Finset.mem_filter.mp (good a)⟩

/-- Hall's theorem gives an injective successor on all network vertices
inside the region. Its image misses both roots and stays outside the shore. -/
theorem IsTwoVertexShore.external_successors {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (W : Finset V) :
    ∃ F : Finset V, x ∈ F ∧ y ∈ F ∧ Disjoint F B ∧
      ∃ f : ↥(F ∩ W) → V, Function.Injective f ∧
        ∀ a, f a ∈ F \ {x, y} ∧ (f a = a.val ∨ G.Adj a.val (f a)) := by
  classical
  obtain ⟨F, hx, hy, dis, hall⟩ := shore.external_hall noShore W
  exact ⟨F, hx, hy, dis, finite_network_successors hall⟩

private theorem successor_exit_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F W : Finset V} (f : ↥(F ∩ W) → V) (inj : Function.Injective f)
    (move : ∀ a, f a ∈ F ∧ (f a = a.val ∨ G.Adj a.val (f a)))
    (P : V → Prop) (preserve : ∀ a, P a.val → P (f a))
    (r : V) (hr : r ∈ F) (start : P r) (source : ∀ i, f i ≠ r) :
    ∃ v ∉ W, ∃ p : G.Walk r v, p.IsPath ∧ (∀ z ∈ p.support, z ∈ F ∧ P z) ∧
      ∀ i, f i ∈ p.support → i.val ∈ p.support := by
  classical
  have grow (k : ℕ) (v : V) (p : G.Walk r v) (path : p.IsPath)
      (inside : ∀ z ∈ p.support, z ∈ F ∧ P z)
      (pred : ∀ i, f i ∈ p.support → i.val ∈ p.support ∧ i.val ≠ v)
      (budget : F.card ≤ p.support.toFinset.card + k) :
      ∃ w ∉ W, ∃ q : G.Walk r w, q.IsPath ∧ (∀ z ∈ q.support, z ∈ F ∧ P z) ∧
        ∀ i, f i ∈ q.support → i.val ∈ q.support := by
    induction k generalizing v with
    | _ =>
      by_cases hv : v ∈ W
      case neg => exact ⟨v, hv, p, path, inside, fun i h ↦ (pred i h).1⟩
      case pos =>
        let a : ↥(F ∩ W) := ⟨v, Finset.mem_inter.mpr ⟨(inside _ p.end_mem_support).1, hv⟩⟩
        have fresh : f a ∉ p.support := fun h ↦ (pred a h).2 rfl
        have ne : f a ≠ v := fun h ↦ fresh
          ((congrArg (fun z ↦ z ∈ p.support) h).mpr p.end_mem_support)
        have edge := (move a).2.resolve_left ne
        let q := p.concat edge
        have members (z : V) : z ∈ q.support ↔ z ∈ p.support ∨ z = f a := by
          simp [q, Walk.support_concat]
        have stays (z : V) (hz : z ∈ q.support) : z ∈ F ∧ P z := by
          rcases (members z).mp hz with h | h
          · exact inside _ h
          · rw [h]
            exact ⟨(move a).1, preserve a (inside _ p.end_mem_support).2⟩
        have plus : q.support.toFinset.card = p.support.toFinset.card + 1 := by
          have eq : q.support.toFinset = insert (f a) p.support.toFinset := by
            ext z
            simp [members, or_comm]
          simp [eq, fresh]
        first
        | exact False.elim (by
            have bound := Finset.card_le_card (show q.support.toFinset ⊆ F from
              fun z hz ↦ (stays z (List.mem_toFinset.mp hz)).1)
            omega)
        | rename_i k ih
          refine ih (f a) q ((Walk.concat_isPath_iff edge).mpr ⟨path, fresh⟩) stays ?_ (by omega)
          intro i hi
          rcases (members _).mp hi with h | h
          · have prev := (pred i h).1
            exact ⟨(members _).mpr (Or.inl prev), fun e ↦ fresh (e ▸ prev)⟩
          · have eq := inj h
            subst i
            exact ⟨(members _).mpr (Or.inl p.end_mem_support), ne.symm⟩
  apply grow F.card r .nil Walk.IsPath.nil
  · simpa using And.intro hr start
  · intro i h
    exact (source i (by simpa using h)).elim
  · omega

theorem disjoint_paths_of_successors {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F W : Finset V} {x y : V} (xy : x ≠ y) (hx : x ∈ F) (hy : y ∈ F)
    (f : ↥(F ∩ W) → V) (inj : Function.Injective f)
    (step : ∀ a, f a ∈ F \ {x, y} ∧ (f a = a.val ∨ G.Adj a.val (f a))) :
    ∃ u ∉ W, ∃ v ∉ W, ∃ (p : G.Walk x u) (q : G.Walk y v),
      p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
      ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ F := by
  classical
  have moves i := And.intro (Finset.mem_sdiff.mp (step i).1).1 (step i).2
  have roots i : f i ≠ x ∧ f i ≠ y := by simpa using (Finset.mem_sdiff.mp (step i).1).2
  obtain ⟨u, hu, p, hp, inside, closed⟩ := successor_exit_path f inj moves (· ≠ y)
    (fun i _ ↦ (roots i).2) x hx xy (fun i ↦ (roots i).1)
  have fresh : y ∉ p.support := fun h ↦ (inside y h).2 rfl
  obtain ⟨v, hv, q, hq, outside, _⟩ := successor_exit_path f inj moves (· ∉ p.support)
    (fun i hi h ↦ hi (closed i h)) y hy fresh (fun i ↦ (roots i).2)
  refine ⟨u, hu, v, hv, p, q, hp, hq, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro z h₁ h₂
    exact (outside z (List.mem_toFinset.mp h₂)).2 (List.mem_toFinset.mp h₁)
  · intro z hz
    exact hz.elim (fun h ↦ (inside z h).1) (fun h ↦ (outside z h).1)

/-- Two disjoint exterior arms from the prescribed roots past any fixed
finite region. The paths, including their endpoints, avoid the shore. -/
theorem IsTwoVertexShore.disjoint_external_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (noShore : NoFiniteShore G 1) (W : Finset V) :
    ∃ u ∉ W, ∃ v ∉ W, ∃ (p : G.Walk x u) (q : G.Walk y v),
      p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
      ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∉ B := by
  classical
  obtain ⟨F, hx, hy, dis, f, inj, step⟩ := shore.external_successors noShore W
  obtain ⟨u, hu, v, hv, p, q, hp, hq, sep, stay⟩ := disjoint_paths_of_successors
    shore.roots_ne hx hy f inj step
  exact ⟨u, hu, v, hv, p, q, hp, hq, sep, fun z hz ↦ Finset.disjoint_left.mp dis (stay z hz)⟩

end Erdos64.ExpanderExactCycles
