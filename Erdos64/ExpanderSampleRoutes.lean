import Erdos64.ExpanderEscapeSamples

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset

variable {V : Type*}

/-- Only edges traversed in one of the listed traces are available to the
routing argument. Staying at a vertex contributes no graph edge. -/
def sampleGraph (G : SimpleGraph V) (ss : List (List V)) : SimpleGraph V :=
  G ⊓ SimpleGraph.fromRel (fun a b ↦ ∃ xs ∈ ss, ∃ i, xs[i]? = some a ∧ xs[i+1]? = some b)

private theorem sample_chain {G : SimpleGraph V} {ss : List (List V)} {xs : List V}
    (hx : xs ∈ ss) (chain : xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b)) :
    xs.IsChain (fun a b ↦ a = b ∨ (sampleGraph G ss).Adj a b) := by
  rw [List.isChain_iff_getElem] at chain ⊢
  intro i hi
  rcases chain i hi with eq | adj
  · exact Or.inl eq
  · refine Or.inr ⟨adj, adj.ne, Or.inl ⟨xs, hx, i, ?_, ?_⟩⟩
    · simp [List.getElem?_eq_getElem (show i < xs.length by omega)]
    · simp [List.getElem?_eq_getElem hi]

private theorem walk_of_sample_chain (J : SimpleGraph V) (r : V) (ws : List V)
    (chain : (r :: ws).IsChain (fun a b ↦ a = b ∨ J.Adj a b)) :
    ∃ v, (r :: ws).getLast? = some v ∧ ∃ p : J.Walk r v,
      p.support ⊆ r :: ws ∧ p.support.tail ⊆ ws := by
  induction ws generalizing r with
  | nil => exact ⟨r, rfl, .nil, fun _ h ↦ h, by simp⟩
  | cons a ws ih =>
    obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨v, last, p, sub, tail⟩ := ih a rest
    refine ⟨v, by simpa using last, ?_⟩
    rcases step with rfl | edge
    · exact ⟨p, fun _ h ↦ List.mem_cons_of_mem _ (sub h), fun _ h ↦ List.mem_cons_of_mem _ (tail h)⟩
    · exact ⟨p.cons edge, List.cons_subset_cons _ sub, sub⟩

/-- If no vertex meets all the sample prefixes, two disjoint simple paths
in their edge union reach distinct sampled endpoints from the two roots. -/
theorem disjoint_paths_to_sample_ends [DecidableEq V] (G : SimpleGraph V) (x y : V)
    (xy : x ≠ y) (ss : List (List V))
    (heads : ∀ xs ∈ ss, xs.head? = some x ∨ xs.head? = some y)
    (valid : ∀ xs ∈ ss, xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b))
    (outside : ∀ xs ∈ ss, ∀ z ∈ xs.tail, z ≠ x ∧ z ≠ y)
    (cover : ∀ z, ∃ xs ∈ ss, z ∉ xs) :
    ∃ xs ∈ ss, ∃ ys ∈ ss, xs ≠ ys ∧ ∃ u v, xs.getLast? = some u ∧ ys.getLast? = some v ∧
      ∃ (p : (sampleGraph G ss).Walk x u) (q : (sampleGraph G ss).Walk y v),
        p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
        ∀ z, z ∈ p.support ∨ z ∈ q.support → z = x ∨ z = y ∨ z ∈ ss.flatten := by
  classical
  let J := sampleGraph G ss
  let F := insert x (insert y ss.flatten.toFinset)
  let ends := (ss.filterMap List.getLast?).toFinset
  let W := F \ ends
  have hxF : x ∈ F := by simp [F]
  have hyF : y ∈ F := by simp [F]
  have hall := finite_network_hall (G := J) (F := F) (W := W) xy (by
    intro z
    obtain ⟨xs, hxs, off⟩ := cover z
    have roots := heads xs hxs
    cases xs with
    | nil => simp at roots
    | cons a ws =>
      obtain ⟨v, last, p, sub, tail⟩ := walk_of_sample_chain J a ws
        (sample_chain hxs (valid _ hxs))
      have endMem : v ∈ ends := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hxs, last⟩)
      refine ⟨a, v, p, by simpa using roots, fun h ↦ (Finset.mem_sdiff.mp h).2 endMem,
        fun hz ↦ off (sub hz), ?_, fun a ha ↦ outside _ hxs a (tail ha)⟩
      intro j hj
      have mem := List.mem_flatten.mpr ⟨_, hxs, sub hj⟩
      simp [F, mem])
  obtain ⟨f, inj, moves⟩ := finite_network_successors hall
  obtain ⟨u, hu, v, hv, p, q, hp, hq, sep, stay⟩ :=
    disjoint_paths_of_successors xy hxF hyF f inj moves
  have atEnd (a : V) (h : a ∈ F) (off : a ∉ W) : ∃ xs ∈ ss, xs.getLast? = some a := by
    have m : a ∈ ends := by by_contra miss; exact off (Finset.mem_sdiff.mpr ⟨h, miss⟩)
    exact List.mem_filterMap.mp (List.mem_toFinset.mp m)
  obtain ⟨xs, hxs, lx⟩ := atEnd u (stay _ (Or.inl p.end_mem_support)) hu
  obtain ⟨ys, hys, ly⟩ := atEnd v (stay _ (Or.inr q.end_mem_support)) hv
  have ne : u ≠ v := fun eq ↦ Finset.disjoint_left.mp sep (List.mem_toFinset.mpr p.end_mem_support)
    (eq.symm ▸ List.mem_toFinset.mpr q.end_mem_support)
  exact ⟨xs, hxs, ys, hys, fun eq ↦ ne (Option.some.inj (lx.symm.trans (eq ▸ ly))),
    u, v, lx, ly, p, q, hp, hq, sep, fun z h ↦ by simpa [F] using stay z h⟩

/-- Cut the samples after at most d steps and route in the graph consisting
of the edges traversed up to that cutoff. -/
def RoutedAt [DecidableEq V] (G : SimpleGraph V) (x y : V) (B : Finset V)
    (cut : List V → ℕ) (ss : List (List V)) : Prop :=
  let pref := ss.map (fun ws ↦ ws.take (cut ws + 1))
  ∃ xs ∈ ss, ∃ ys ∈ ss, xs ≠ ys ∧ ∃ u v,
    (xs.take (cut xs + 1)).getLast? = some u ∧ (ys.take (cut ys + 1)).getLast? = some v ∧
      ∃ (p : (sampleGraph G pref).Walk x u) (q : (sampleGraph G pref).Walk y v),
        p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ z, z ∈ p.support ∨ z ∈ q.support → z ∉ B) ∧
        ∀ z, z ∈ p.support ∨ z ∈ q.support → z = x ∨ z = y ∨ z ∈ pref.flatten

private theorem routedAt_of_cover [DecidableEq V] (G : SimpleGraph V) {x y : V}
    {B : Finset V} (shore : IsTwoVertexShore G B x y) (cut : List V → ℕ) (ss : List (List V))
    (heads : ∀ xs ∈ ss, xs.head? = some x ∨ xs.head? = some y)
    (valid : ∀ xs ∈ ss, xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b))
    (safe : ∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ insert x (insert y B))
    (cover : ∀ z, ∃ xs ∈ ss, z ∉ xs) : RoutedAt G x y B cut ss := by
  classical
  let pref := ss.map (fun ws ↦ ws.take (cut ws + 1))
  have tailSub (ws : List V) : (ws.take (cut ws + 1)).tail ⊆ ws.tail := by
    cases ws with
    | nil => simp
    | cons a ws => exact List.take_subset _ _
  obtain ⟨l, hl, m, hm, lm, u, v, ul, vm, p, q, hp, hq, dis, support⟩ :=
    disjoint_paths_to_sample_ends G x y shore.roots_ne pref (by
      intro l hl
      obtain ⟨ws,hws,rfl⟩ := List.mem_map.mp hl
      have root := heads ws hws
      cases ws <;> exact root) (by
      intro l hl
      obtain ⟨ws,hws,rfl⟩ := List.mem_map.mp hl
      exact (valid ws hws).take _) (by
      intro l hl z hz
      obtain ⟨ws,hws,rfl⟩ := List.mem_map.mp hl
      have s := safe ws hws z (tailSub _ hz)
      simp only [Finset.mem_insert, not_or] at s
      exact ⟨s.1,s.2.1⟩) (by
      intro z
      obtain ⟨ws,hw,hz⟩ := cover z
      exact ⟨_,List.mem_map_of_mem hw, fun h ↦ hz (List.take_subset _ _ h)⟩)
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hl
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hm
  refine ⟨xs,hxs,ys,hys,fun e ↦ lm (congrArg (fun ws ↦ List.take (cut ws + 1) ws) e),
    u,v,ul,vm,p,q,hp,hq,dis,?_,support⟩
  intro z hz
  rcases support z hz with rfl | rfl | mem
  · exact shore.left_outside
  · exact shore.right_outside
  · obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp mem
    obtain ⟨ws,hws,rfl⟩ := List.mem_map.mp hl
    have zw := List.take_subset _ _ zl
    obtain (_ | ⟨a,as⟩) := ws
    · simp at zw
    · rcases List.mem_cons.mp zw with rfl | h
      · rcases heads _ hws with hx | hy
        · exact (Option.some.inj hx) ▸ shore.left_outside
        · exact (Option.some.inj hy) ▸ shore.right_outside
      · have s := safe _ hws z h
        simp only [Finset.mem_insert, not_or] at s
        exact s.2.2

open private localWalkMean_mono_on_traces localLazyKernel_nonneg from Erdos64.ExpanderEscapeArcs

private theorem sampleMean_mono_valid (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) (n : ℕ) (rs : List V)
    (f g : List (List V) → ℝ)
    (bound : ∀ ss, List.Forall₂ (fun r (xs : List V) ↦ xs.head? = some r ∧
      xs.length = n+1 ∧ xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b)) rs ss → f ss ≤ g ss) :
    sampleMean G D n rs f ≤ sampleMean G D n rs g := by
  induction rs generalizing f g with
  | nil => exact bound [] .nil
  | cons r rs ih =>
    have valid a b (h : b ∈ lazySuccessors G a) : a = b ∨ G.Adj a b := by
      simpa [lazySuccessors, eq_comm] using h
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
    intro xs len head chain
    exact ih _ _ (fun ss h ↦ bound _ (.cons ⟨head,len,chain⟩ h))

private theorem related_start {α β : Type*} {R : α → β → Prop} {rs : List α} {ss : List β}
    (related : List.Forall₂ R rs ss) {b : β} (hb : b ∈ ss) : ∃ a ∈ rs, R a b := by
  induction related with
  | nil => simp at hb
  | cons rel _ ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact ⟨_, List.mem_cons_self, rel⟩
    · obtain ⟨a, ha, ok⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, ok⟩

open private finite_rootedBall edist_le_of_lazyTrace from Erdos64.ExpanderEscapeArcs

/-- For each trace, its last visit to the union of the initial segments
is at a vertex of its own initial segment: that visit is strictly after k,
so no other trace can contain the vertex. -/
private theorem last_network_visit (ss : List (List V)) (k L : ℕ)
    (long : ∀ ws ∈ ss, k+1 < ws.length)
    (early : ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
      xs[s]? = some z ∧ ys[t]? = some z))
    (away : ∀ ws ∈ ss, ∀ t z, L < t → ws[t]? = some z → z ∉ (ss.map (List.take (k+2))).flatten)
    (ws : List V) (hw : ws ∈ ss) :
    ∃ i ≤ k+1, ∃ m ≤ L, k < m ∧ ∃ z, (ws.take (i+1)).getLast? = some z ∧
      ws[m]? = some z ∧ ∀ t a, m < t → ws[t]? = some a → a ∉ (ss.map (List.take (k+2))).flatten := by
  classical
  let C := (ss.map (List.take (k+2))).flatten
  let times := (Finset.range ws.length).filter (fun t ↦ ∃ z ∈ C, ws[t]? = some z)
  have ht := long ws hw
  let w := ws[k+1]
  have visit : ws[k+1]? = some w := List.getElem?_eq_getElem ht
  have pref : (ws.take (k+2))[k+1]? = some w := by
    rw [List.getElem?_take_of_lt (by omega : k+1 < k+2)]; exact visit
  have first : k+1 ∈ times := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, w,
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hw, List.mem_of_getElem? pref⟩, visit⟩
  let m := times.max' ⟨_,first⟩
  have mlate : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_max' _ _ first)
  obtain ⟨z, mem, hit⟩ := (Finset.mem_filter.mp (Finset.max'_mem times ⟨_,first⟩)).2
  obtain ⟨pre, hpre, hz⟩ := List.mem_flatten.mp mem
  obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hpre
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
  have length := (List.getElem?_eq_some_iff.mp hi).1
  have small : i < k+2 := lt_of_lt_of_le length (List.length_take_le ..)
  rw [List.getElem?_take_of_lt small] at hi
  have same : ws = ys := by
    by_contra ne
    have symm : Symmetric (fun xs ys : List V ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
        xs[s]? = some z ∧ ys[t]? = some z) := by
      rintro a b h ⟨s,t,z,late,hb,ha⟩
      exact h ⟨t,s,z,late.symm,ha,hb⟩
    exact early.forall symm hw hy ne ⟨m,i,z,Or.inl mlate,hit,hi⟩
  subst ys
  refine ⟨i, by omega, m, le_of_not_gt (fun big ↦ away ws hw m z big hit mem), mlate, z,
    by simp [List.getLast?_take, hi], hit, fun t a after h hm ↦ ?_⟩
  have good : t ∈ times := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (List.getElem?_eq_some_iff.mp h).1, a, hm, h⟩
  exact after.not_ge (Finset.le_max' _ _ good)

/-- The tips of paths routed at variable prefix lengths can be matched to
last-visit times bounded independently of the sample horizon. -/
def RoutedExits [DecidableEq V] (G : SimpleGraph V) (x y : V) (B : Finset V)
    (k L : ℕ) (ss : List (List V)) : Prop :=
  ∃ cut : List V → ℕ, RoutedAt G x y B cut ss ∧ ∀ ws ∈ ss,
    cut ws ≤ k+1 ∧ ∃ m ≤ L, k < m ∧ ∃ z, (ws.take (cut ws + 1)).getLast? = some z ∧
      ws[m]? = some z ∧ ∀ t a, m < t → ws[t]? = some a → a ∉ (ss.map (List.take (k+2))).flatten

/-- At the selected bounded times the two actual sample suffixes satisfy
the joint escape test for the shore, both roots and the initial network. -/
theorem RoutedExits.exists_safe_tails [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {B : Finset V} {k L : ℕ} {ss : List (List V)} (routed : RoutedExits G x y B k L ss)
    (safe : ∀ ws ∈ ss, ∀ z ∈ ws.tail, z ∉ insert x (insert y B))
    (early : ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
      xs[s]? = some z ∧ ys[t]? = some z)) :
    ∃ xs ∈ ss, ∃ ys ∈ ss, xs ≠ ys ∧ ∃ m ≤ L, ∃ n ≤ L, ∃ u v,
      xs[m]? = some u ∧ ys[n]? = some v ∧
      (∃ (p : G.Walk x u) (q : G.Walk y v), p.IsPath ∧ q.IsPath ∧
        Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ z, z ∈ p.support ∨ z ∈ q.support → z ∉ B) ∧
        ∀ z, z ∈ p.support ∨ z ∈ q.support →
          z ∈ insert x (insert y B) ∪ (ss.map (List.take (k+2))).flatten.toFinset) ∧
      ArcSafe (insert x (insert y B) ∪ (ss.map (List.take (k+2))).flatten.toFinset)
        (xs.drop m) (ys.drop n) := by
  classical
  obtain ⟨cut, routes, ends⟩ := routed
  obtain ⟨xs,hx,ys,hy,ne,u,v,ux,vy,p,q,hp,hq,dis,out,support⟩ := routes
  obtain ⟨_,m,ml,km,a,ha,hit,off⟩ := ends xs hx
  obtain ⟨_,n,nl,kn,b,hb,hit',off'⟩ := ends ys hy
  obtain rfl : a = u := Option.some.inj (ha.symm.trans ux)
  obtain rfl : b = v := Option.some.inj (hb.symm.trans vy)
  refine ⟨xs,hx,ys,hy,ne,m,ml,n,nl,a,b,hit,hit',?_,?_⟩
  · let incl : sampleGraph G (ss.map (fun ws ↦ ws.take (cut ws + 1))) ≤ G := inf_le_left
    let i := SimpleGraph.Hom.ofLE incl
    have same {r s} (w : (sampleGraph G (ss.map (fun ws ↦ ws.take (cut ws+1)))).Walk r s) :
        (w.map i).support = w.support := by simp [Walk.support_map, i, SimpleGraph.Hom.ofLE]
    refine ⟨p.map i, q.map i, Walk.map_isPath_of_injective (f := i) (fun _ _ h ↦ h) hp,
      Walk.map_isPath_of_injective (f := i) (fun _ _ h ↦ h) hq, ?_, ?_, ?_⟩
    · simpa only [same] using dis
    · simpa only [same] using out
    · intro z hz
      rcases support z (by simpa only [same] using hz) with rfl | rfl | mem
      · simp
      · simp
      · obtain ⟨pre, hpre, hz⟩ := List.mem_flatten.mp mem
        obtain ⟨ws, hw, rfl⟩ := List.mem_map.mp hpre
        have le := (ends ws hw).1
        have sub : ws.take (cut ws + 1) ⊆ ws.take (k+2) := by
          intro a ha
          obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp ha
          have bound := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).1 (List.length_take_le ..)
          rw [List.getElem?_take_of_lt bound] at hit
          exact List.mem_iff_getElem?.mpr ⟨j, (List.getElem?_take_of_lt (by omega : j < k+2)).trans hit⟩
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hw, sub hz⟩))
  · have avoids (ws : List V) (hw : ws ∈ ss) (j : ℕ)
        (after : ∀ t z, j < t → ws[t]? = some z → z ∉ (ss.map (List.take (k+2))).flatten) :
        ∀ t z, 0 < t → (ws.drop j)[t]? = some z →
          z ∉ insert x (insert y B) ∪ (ss.map (List.take (k+2))).flatten.toFinset := by
      intro t z positive hz
      rw [List.getElem?_drop] at hz
      have mem : z ∈ ws.tail := by
        cases ws with
        | nil => simp at hz
        | cons a rest =>
          have index : j+t = (j+t-1)+1 := by omega
          rw [index, List.getElem?_cons_succ] at hz
          exact List.mem_of_getElem? hz
      exact fun h ↦ (Finset.mem_union.mp h).elim (safe ws hw z mem)
        (fun h ↦ after (j+t) z (by omega) hz (List.mem_toFinset.mp h))
    refine ⟨avoids xs hx m off, avoids ys hy n off', ?_⟩
    intro s t z h₁ h₂
    rw [List.getElem?_drop] at h₁ h₂
    have symm : Symmetric (fun xs ys : List V ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
        xs[s]? = some z ∧ ys[t]? = some z) := by
      rintro a b h ⟨i,j,z,late,hb,ha⟩
      exact h ⟨j,i,z,late.symm,ha,hb⟩
    exact early.forall symm hx hy ne ⟨_,_,z,Or.inl (by omega : k < m+s),h₁,h₂⟩

/-- The disjoint routing at the fixed initial cutoff and the late return
bound hold on one event with mass uniform in the horizon. All samples avoid
the whole initial network after the second cutoff. -/
theorem IsTwoVertexShore.routed_samples_avoid_initial_network_of_tail_control [DecidableEq V]
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)] {x y : V} {B : Finset V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D) :
    ∃ rs : List V, (∀ r ∈ rs, r = x ∨ r = y) ∧ ∃ k L : ℕ, k < L ∧ ∃ ε > 0, ∀ n,
      ε ≤ sampleMean G D n rs (fun ss ↦ eventIndicator
        (RoutedAt G x y B (fun _ ↦ k+1) ss ∧ (k < n → RoutedExits G x y B k L ss) ∧
         (∀ ws ∈ ss, ∀ z ∈ ws.tail, z ∉ insert x (insert y B)) ∧
         ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
           xs[s]? = some z ∧ ys[t]? = some z) ∧
         ∀ ws ∈ ss, ∀ t z, L < t → ws[t]? = some z →
           z ∉ (ss.map (List.take (k+2))).flatten)) := by
  classical
  obtain ⟨rs, roots, k, γ, pos, good⟩ := shore.finite_samples_early_intersections_of_tail_control G
    noShore dpos cap control
  let ball (r : V) := (finite_rootedBall G r (k+1)).toFinset
  obtain ⟨L, away⟩ := sampleMean_avoid_finite_after_of_tail_bound G dpos cap rs _ pos good
    (ball x ∪ ball y) (fun ε ep ↦ by
      obtain ⟨L, bound⟩ := control.returnTail _ ε ep
      exact ⟨L, bound L le_rfl⟩)
  refine ⟨rs, roots, k, max (k+1) L, by omega, γ / 2, by positivity, fun n ↦ (away n).trans ?_⟩
  apply sampleMean_mono_valid G dpos cap
  intro ss aligned
  dsimp only
  unfold eventIndicator
  split
  · rename_i hit
    obtain ⟨⟨⟨safe, cover⟩, early⟩, late⟩ := hit
    have start (ws : List V) (hw : ws ∈ ss) : ws.head? = some x ∨ ws.head? = some y := by
      obtain ⟨r, hr, head, _⟩ := related_start aligned hw
      rcases roots r hr with rfl | rfl <;> simp [head]
    have valid (ws : List V) (hw : ws ∈ ss) := (related_start aligned hw).choose_spec.2.2.2
    have offNet : ∀ ws ∈ ss, ∀ t z, max (k+1) L < t → ws[t]? = some z →
        z ∉ (ss.map (List.take (k+2))).flatten := by
      intro ws hw t z ht hz mem
      obtain ⟨pref, hp, mem⟩ := List.mem_flatten.mp mem
      obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp mem
      have hi := (List.getElem?_eq_some_iff.mp h).1
      have bound : i < k+2 := lt_of_lt_of_le hi (List.length_take_le ..)
      rw [List.getElem?_take_of_lt bound] at h
      obtain ⟨r, hr, head, _, chain⟩ := related_start aligned hxs
      have dist : G.edist r z ≤ (k+1 : ℕ) :=
        (edist_le_of_lazyTrace head chain h).trans (by exact_mod_cast Nat.le_of_lt_succ bound)
      have inBall : z ∈ ball r := by simpa [ball, rootedBall] using dist
      apply late ws hw t z (by omega) hz
      rcases roots r hr with rfl | rfl
      · exact Finset.mem_union_left _ inBall
      · exact Finset.mem_union_right _ inBall
    apply le_of_eq
    symm
    apply if_pos
    refine ⟨routedAt_of_cover G shore _ ss start valid safe cover, ?_, safe, early, offNet⟩
    intro hn
    have long (ws : List V) (hw : ws ∈ ss) : k+1 < ws.length := by
      obtain ⟨r,hr,_,len,_⟩ := related_start aligned hw
      omega
    choose cut hcut using (fun ws : {ws // ws ∈ ss} ↦
      last_network_visit ss k _ long early offNet ws.val ws.property)
    let c (ws : List V) := if h : ws ∈ ss then cut ⟨ws,h⟩ else 0
    exact ⟨c, routedAt_of_cover G shore c ss start valid safe cover, fun ws hw ↦ by
      simpa [c, hw] using hcut ⟨ws,hw⟩⟩
  · split <;> norm_num

theorem IsTwoVertexShore.routed_samples_avoid_initial_network [DecidableEq V]
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)] {x y : V} {B : Finset V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (conn : G.Connected) {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ rs : List V, (∀ r ∈ rs, r = x ∨ r = y) ∧ ∃ k L : ℕ, k < L ∧ ∃ ε > 0, ∀ n,
      ε ≤ sampleMean G D n rs (fun ss ↦ eventIndicator
        (RoutedAt G x y B (fun _ ↦ k+1) ss ∧ (k < n → RoutedExits G x y B k L ss) ∧
         (∀ ws ∈ ss, ∀ z ∈ ws.tail, z ∉ insert x (insert y B)) ∧
         ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
           xs[s]? = some z ∧ ys[t]? = some z) ∧
         ∀ ws ∈ ss, ∀ t z, L < t → ws[t]? = some z →
           z ∉ (ss.map (List.take (k+2))).flatten)) :=
  shore.routed_samples_avoid_initial_network_of_tail_control noShore dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat)

end Erdos64.ExpanderExactCycles
