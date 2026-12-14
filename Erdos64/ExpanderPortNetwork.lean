import Erdos64.ExpanderPortIncrements
import Erdos64.ExpanderSampleRoutes

namespace Erdos64.ExpanderExactCycles

open Finset SimpleGraph
open scoped Classical

open private exists_crossing_of_walk from Erdos64.ExpanderShorePaths

/-- Ordinary vertices may keep their own slots. Ports must move immediately
along a network edge. All actual moves land outside the full source set. -/
noncomputable def portNetworkOptions {V P : Type*} [Fintype P] [DecidableEq V]
    (J : SimpleGraph V) (F : Finset V) (root : P ↪ V) : V ⊕ P → Finset V :=
  let next (x : V) := (F \ univ.map root).filter (J.Adj x)
  Sum.elim (fun x ↦ insert x (next x)) (fun i ↦ next (root i))

/-- If no cut smaller than k meets all permitted source-to-exterior
paths, k distinct permitted ports can be matched in the same network.
Auxiliary rows reserve their root slots, forcing these roots to move. -/
theorem matchablePorts_of_no_small_cut {V P : Type*} [Fintype P] [DecidableEq V]
    (J : SimpleGraph V) (F H : Finset V) (root : P ↪ V)
    (dis : Disjoint H (univ.map root)) (allowed : Finset P) (k : ℕ)
    (routes : ∀ S : Finset V, S.card < k →
      ∃ i ∈ allowed, ∃ v, ∃ p : J.Walk (root i) v,
        v ∉ H ∪ univ.map root ∧ (∀ z ∈ p.support, z ∉ S) ∧
        ∀ z ∈ p.support.tail, z ∈ F \ univ.map root) :
    ∃ B ⊆ allowed, B.card = k ∧ MatchablePorts H (portNetworkOptions J F root) B := by
  classical
  let K := allowed.map root
  let U := H ∪ K
  let next (x : V) := (F \ univ.map root).filter (J.Adj x)
  let opts : V ⊕ Fin k → Finset V := Sum.elim (fun x ↦ insert x (next x)) (fun _ ↦ K)
  let A := U.disjSum (univ : Finset (Fin k))
  have hall : HasSuccessorMatching opts A := by
    intro X sub
    let Y := X.toLeft
    let N := X.biUnion opts
    have incl : Y ⊆ N := fun x hx ↦ mem_biUnion.mpr
      ⟨Sum.inl x,mem_toLeft.mp hx,mem_insert_self ..⟩
    have split : Y.card + X.toRight.card = X.card := card_toLeft_add_card_toRight
    by_contra! deficit
    change N.card < X.card at deficit
    have le := card_le_card incl
    obtain ⟨d,hd⟩ := card_pos.mp (by omega : 0 < X.toRight.card)
    have kin : K ⊆ N := subset_biUnion_of_mem opts (mem_toRight.mp hd)
    have rem := card_sdiff_add_card_eq_card incl
    have cap := card_le_univ X.toRight
    simp only [Fintype.card_fin] at cap
    obtain ⟨i,hi,v,p,out,avoid,inside⟩ := routes (N \ Y) (by omega)
    have start : root i ∈ Y := by
      by_contra miss
      exact avoid _ p.start_mem_support (mem_sdiff.mpr ⟨kin (mem_map.mpr ⟨i,hi,rfl⟩),miss⟩)
    have yU : Y ⊆ U := fun _ hx ↦ inl_mem_disjSum.mp (sub (mem_toLeft.mp hx))
    have endOut : v ∉ Y := by
      intro hv
      rcases mem_union.mp (yU hv) with h | h
      · exact out (mem_union_left _ h)
      · obtain ⟨j,_,rfl⟩ := mem_map.mp h
        exact out (mem_union_right _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
    obtain ⟨a,ha,z,hz,off,e⟩ := exists_crossing_of_walk p Y start endOut
    have step : z ∈ opts (Sum.inl a) := mem_insert_of_mem (mem_filter.mpr ⟨inside z hz,e⟩)
    exact avoid z (List.mem_of_mem_tail hz)
      (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨Sum.inl a,mem_toLeft.mp ha,step⟩,off⟩)
  obtain ⟨f,inj,good⟩ := (successorMatching_iff opts A).mp hall
  let aux (d : Fin k) : ↥A := ⟨Sum.inr d,inr_mem_disjSum.mpr (mem_univ _)⟩
  have pick (d) : ∃ i ∈ allowed, root i = f (aux d) := mem_map.mp (good (aux d))
  choose r hr eq using pick
  have rinj : Function.Injective r := by
    intro i j same
    have h := inj ((eq i).symm.trans ((congrArg root same).trans (eq j)))
    exact Sum.inr.inj (congrArg Subtype.val h)
  let B := univ.image r
  have member {i} (hi : i ∈ B) : i ∈ allowed := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp hi
    exact hr d
  refine ⟨B,fun _ h ↦ member h,by simp [B,card_image_of_injective _ rinj],?_⟩
  let src : V ⊕ P → V := Sum.elim id root
  let row (a : ↥(H.disjSum B)) : ↥A := ⟨Sum.inl (src a.val),by
    apply inl_mem_disjSum.mpr
    rcases a with ⟨x | i,h⟩
    · exact mem_union_left _ (inl_mem_disjSum.mp h)
    · exact mem_union_right _ (mem_map.mpr ⟨i,member (inr_mem_disjSum.mp h),rfl⟩)⟩
  have rowinj : Function.Injective row := by
    rintro ⟨x | i,hx⟩ ⟨y | j,hy⟩ h <;>
      have same := Sum.inl.inj (congrArg Subtype.val h)
    · exact Subtype.ext (congrArg Sum.inl same)
    · exact (disjoint_left.mp dis (inl_mem_disjSum.mp hx)
        (mem_map.mpr ⟨j,mem_univ _,same.symm⟩)).elim
    · exact (disjoint_left.mp dis (inl_mem_disjSum.mp hy)
        (mem_map.mpr ⟨i,mem_univ _,same⟩)).elim
    · exact Subtype.ext (congrArg Sum.inr (root.injective same))
  apply (successorMatching_iff _ _).mpr
  refine ⟨f ∘ row,inj.comp rowinj,?_⟩
  rintro ⟨x | i,h⟩
  · exact good (row ⟨Sum.inl x,h⟩)
  · let a : ↥(H.disjSum B) := ⟨Sum.inr i,h⟩
    have move := mem_insert.mp (good (row a))
    apply move.resolve_left
    intro stay
    obtain ⟨d,_,hd⟩ := mem_image.mp (inr_mem_disjSum.mp h)
    have impossible := inj (show f (row a) = f (aux d) from
      stay.trans ((congrArg root hd.symm).trans (eq d)))
    exact Sum.noConfusion (congrArg Subtype.val impossible)

/-- Recover disjoint paths for any two matched ports in the original
finite edge network. The other cycle vertices are absent, including
other ports that might have been selected in the same matching. -/
theorem matched_ports_disjoint_paths {V P : Type*} [Fintype P] [DecidableEq V]
    (J : SimpleGraph V) (F H : Finset V) (root : P ↪ V) (sub : H ⊆ F)
    (dis : Disjoint H (univ.map root)) {B : Finset P}
    (matching : MatchablePorts H (portNetworkOptions J F root) B)
    {i j : P} (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) :
    ∃ u ∈ F \ (H ∪ univ.map root), ∃ v ∈ F \ (H ∪ univ.map root),
      ∃ (p : J.Walk (root i) u) (q : J.Walk (root j) v), p.IsPath ∧ q.IsPath ∧
        Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ z ∈ p.support, z = root i ∨ z ∈ F \ univ.map root) ∧
        (∀ z ∈ q.support, z = root j ∨ z ∈ F \ univ.map root) := by
  classical
  obtain ⟨f,inj,ok⟩ := (successorMatching_iff _ _).mp matching
  let K := univ.map root
  let W := H ∪ {root i,root j}
  let U := W ∪ (F \ K)
  have memK (a : P) : root a ∈ K := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  have ne : root i ≠ root j := root.injective.ne ij
  let src : V ⊕ P → V := Sum.elim id root
  have lift (x : ↥(U ∩ W)) : ∃ a : ↥(H.disjSum B), src a.val = x.val := by
    rcases mem_union.mp (mem_inter.mp x.property).2 with h | h
    · exact ⟨⟨.inl x.val,inl_mem_disjSum.mpr h⟩,rfl⟩
    rcases mem_insert.mp h with h | h
    · exact ⟨⟨.inr i,inr_mem_disjSum.mpr hi⟩,h.symm⟩
    · exact ⟨⟨.inr j,inr_mem_disjSum.mpr hj⟩,(mem_singleton.mp h).symm⟩
  choose row same using lift
  have rowinj : Function.Injective row := fun x y eq ↦
    Subtype.ext ((same x).symm.trans ((congrArg (fun a ↦ src a.val) eq).trans (same y)))
  have move (x : ↥(U ∩ W)) : f (row x) ∈ U \ {root i,root j} ∧
      (f (row x) = x.val ∨ J.Adj x.val (f (row x))) := by
    have good := ok (row x)
    have idX := same x
    have fromNext {z : V} (hz : z ∈ F \ K) : z ∈ U \ {root i,root j} := by
      refine mem_sdiff.mpr ⟨mem_union_right _ hz,?_⟩
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact (mem_sdiff.mp hz).2 (memK i)
      · exact (mem_sdiff.mp hz).2 (mem_singleton.mp h ▸ memK j)
    rcases e : row x with ⟨a | a,h⟩ <;> rw [e] at good idX
    · change a = x.val at idX
      rcases mem_insert.mp good with stay | step
      · have inH := inl_mem_disjSum.mp h
        have outK := fun hz ↦ disjoint_left.mp dis inH hz
        exact ⟨fromNext (by rw [stay]; exact mem_sdiff.mpr ⟨sub inH,outK⟩),Or.inl (stay.trans idX)⟩
      · obtain ⟨hz,edge⟩ := mem_filter.mp step
        exact ⟨fromNext hz,Or.inr (idX ▸ edge)⟩
    · change root a = x.val at idX
      obtain ⟨hz,edge⟩ := mem_filter.mp good
      exact ⟨fromNext hz,Or.inr (idX ▸ edge)⟩
  have starts (z) (hz : z ∈ ({root i,root j} : Finset V)) : z ∈ U :=
    mem_union_left _ (mem_union_right _ hz)
  obtain ⟨u,hu,v,hv,p,q,hp,hq,sep,within⟩ := disjoint_paths_of_successors
    (G := J) ne (starts _ (by simp)) (starts _ (by simp)) (f ∘ row) (inj.comp rowinj) move
  have exit {z} (out : z ∉ W) (h : z ∈ U) : z ∈ F \ (H ∪ K) := by
    obtain ⟨hz,offK⟩ := mem_sdiff.mp ((mem_union.mp h).resolve_left out)
    exact mem_sdiff.mpr ⟨hz,fun m ↦ (mem_union.mp m).elim (fun h ↦ out (mem_union_left _ h)) offK⟩
  have classify {z} (h : z ∈ U) : z = root i ∨ z = root j ∨ z ∈ F \ K := by
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨sub h,fun hz ↦ disjoint_left.mp dis h hz⟩))
      · simpa [or_assoc] using (show z ∈ ({root i,root j} : Finset V) ∨ z ∈ F \ K from Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨u,exit hu (within u (Or.inl p.end_mem_support)),v,exit hv (within v (Or.inr q.end_mem_support)),
    p,q,hp,hq,sep,?_,?_⟩
  · intro z hz
    rcases classify (within z (Or.inl hz)) with h | rfl | h
    · exact Or.inl h
    · exact (disjoint_left.mp sep (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr q.start_mem_support)).elim
    · exact Or.inr h
  · intro z hz
    rcases classify (within z (Or.inr hz)) with rfl | h | h
    · exact (disjoint_left.mp sep (List.mem_toFinset.mpr p.start_mem_support) (List.mem_toFinset.mpr hz)).elim
    · exact Or.inl h
    · exact Or.inr h

open private sample_chain walk_of_sample_chain from Erdos64.ExpanderSampleRoutes

/-- Matchability in the actual edge union of the sample prefixes. All
non-source, non-terminal vertices are mandatory internal rows. -/
noncomputable def samplePorts {V P : Type*} [DecidableEq V] [Fintype P] (G : SimpleGraph V)
    (root : P ↪ V) (ss : List (List V)) : Finset P → Prop :=
  let F := ss.flatten.toFinset
  let H := F \ (univ.map root ∪ (ss.filterMap List.getLast?).toFinset)
  MatchablePorts H (portNetworkOptions (sampleGraph G ss) F root)

theorem samplePorts_rank_of_cut_avoidance {V P : Type*} [DecidableEq V] [Fintype P]
    (G : SimpleGraph V) (root : P ↪ V) (ss : List (List V))
    (chain : ∀ xs ∈ ss, xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b))
    (allowed : Finset P) (k : ℕ)
    (cover : ∀ S : Finset V, S.card < k → ∃ i ∈ allowed, ∃ xs ∈ ss,
      xs.head? = some (root i) ∧ (∀ z ∈ xs, z ∉ S) ∧
      (∀ z ∈ xs.tail, z ∉ univ.map root) ∧ ∃ v ∉ univ.map root, xs.getLast? = some v) :
    ∃ B ⊆ allowed, B.card = k ∧ samplePorts G root ss B := by
  classical
  let K := univ.map root
  let F := ss.flatten.toFinset
  let E := (ss.filterMap List.getLast?).toFinset
  let H := F \ (K ∪ E)
  have dis : Disjoint H K := disjoint_left.mpr fun _ h hx ↦
    (mem_sdiff.mp h).2 (mem_union_left _ hx)
  apply matchablePorts_of_no_small_cut (sampleGraph G ss) F H root dis allowed k
  intro S small
  obtain ⟨i,hi,xs,hxs,head,avoid,safe,v,off,last⟩ := cover S small
  cases xs with
  | nil => simp at head
  | cons x ws =>
    obtain rfl : x = root i := Option.some.inj head
    obtain ⟨w,hw,p,sp,tail⟩ := walk_of_sample_chain (sampleGraph G ss) (root i) ws
      (sample_chain hxs (chain _ hxs))
    obtain rfl := Option.some.inj (hw.symm.trans last)
    have inE : w ∈ E := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hxs,hw⟩)
    refine ⟨i,hi,w,p,?_,fun z hz ↦ avoid z (sp hz),fun z hz ↦ ?_⟩
    · intro mem
      rcases mem_union.mp mem with h | h
      · exact (mem_sdiff.mp h).2 (mem_union_right _ inE)
      · exact off h
    · exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr
        (List.mem_flatten.mpr ⟨_,hxs,List.mem_cons_of_mem _ (tail hz)⟩),safe z (tail hz)⟩

/-- Any two selected sources route to the ends of two different sample
prefixes. All traversed edges are sample edges, and neither path visits
another source. -/
theorem samplePorts_disjoint_routes {V P : Type*} [DecidableEq V] [Fintype P]
    (G : SimpleGraph V) (root : P ↪ V) (ss : List (List V))
    {B : Finset P} (matching : samplePorts G root ss B) {i j : P}
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) :
    ∃ xs ∈ ss, ∃ ys ∈ ss, xs ≠ ys ∧ ∃ u v, xs.getLast? = some u ∧ ys.getLast? = some v ∧
      ∃ (p : (sampleGraph G ss).Walk (root i) u) (q : (sampleGraph G ss).Walk (root j) v),
        p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ z ∈ p.support, z = root i ∨ z ∈ ss.flatten.toFinset \ univ.map root) ∧
        (∀ z ∈ q.support, z = root j ∨ z ∈ ss.flatten.toFinset \ univ.map root) := by
  classical
  let K := univ.map root
  let F := ss.flatten.toFinset
  let E := (ss.filterMap List.getLast?).toFinset
  let H := F \ (K ∪ E)
  have dis : Disjoint H K := disjoint_left.mpr fun _ h hx ↦ (mem_sdiff.mp h).2 (mem_union_left _ hx)
  obtain ⟨u,hu,v,hv,p,q,hp,hq,sep,sp,sq⟩ := matched_ports_disjoint_paths
    (sampleGraph G ss) F H root sdiff_subset dis matching hi hj ij
  have atEnd {z} (hz : z ∈ F \ (H ∪ K)) : ∃ xs ∈ ss, xs.getLast? = some z := by
    obtain ⟨hz,off⟩ := mem_sdiff.mp hz
    apply List.mem_filterMap.mp
    apply List.mem_toFinset.mp
    change z ∈ E
    by_contra miss
    exact off (mem_union_left _ (mem_sdiff.mpr ⟨hz,fun m ↦ (mem_union.mp m).elim
      (fun h ↦ off (mem_union_right _ h)) miss⟩))
  obtain ⟨xs,hx,ex⟩ := atEnd hu
  obtain ⟨ys,hy,ey⟩ := atEnd hv
  refine ⟨xs,hx,ys,hy,?_,u,v,ex,ey,p,q,hp,hq,sep,sp,sq⟩
  rintro rfl
  obtain rfl := Option.some.inj (ex.symm.trans ey)
  exact disjoint_left.mp sep (List.mem_toFinset.mpr p.end_mem_support) (List.mem_toFinset.mpr q.end_mem_support)

/-- The same prefix network supports all singleton tests and contains a
matchable triple. Truncating full safe traces preserves avoidance of any
two-vertex cut, provided each chosen endpoint is outside the source set. -/
theorem samplePorts_at_prefixes {V P : Type*} [DecidableEq V] [Fintype P]
    (G : SimpleGraph V) (root : P ↪ V) (ss : List (List V)) (cut : List V → ℕ)
    (valid : ∀ xs ∈ ss, xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b))
    (heads : ∀ xs ∈ ss, ∃ i, xs.head? = some (root i))
    (each : ∀ i, ∃ xs ∈ ss, xs.head? = some (root i))
    (safe : ∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ univ.map root)
    (ends : ∀ xs ∈ ss, ∃ z ∉ univ.map root, (xs.take (cut xs + 1)).getLast? = some z)
    (cover : ∀ S : Finset V, S.card ≤ 2 → ∃ xs ∈ ss, ∀ z ∈ xs, z ∉ S) :
    let I := samplePorts G root (ss.map (fun xs ↦ xs.take (cut xs + 1)))
    (∀ i, I {i}) ∧ ∃ B, I B ∧ 3 ≤ B.card := by
  classical
  let pref (xs : List V) := xs.take (cut xs + 1)
  let ps := ss.map pref
  have chain (ys) (hy : ys ∈ ps) : ys.IsChain (fun a b ↦ a = b ∨ G.Adj a b) := by
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hy
    exact (valid xs hxs).take _
  have test (A : Finset P) (k : ℕ)
      (hits : ∀ S : Finset V, S.card < k → ∃ i ∈ A, ∃ xs ∈ ss,
        xs.head? = some (root i) ∧ ∀ z ∈ xs, z ∉ S) :
      ∃ B ⊆ A, B.card = k ∧ samplePorts G root ps B := by
    apply samplePorts_rank_of_cut_avoidance G root ps chain A k
    intro S small
    obtain ⟨i,hi,xs,hxs,head,off⟩ := hits S small
    refine ⟨i,hi,pref xs,List.mem_map_of_mem hxs,?_,fun z hz ↦ off z (List.take_subset _ _ hz),
      ?_,ends xs hxs⟩
    · cases xs <;> simpa [pref] using head
    · cases xs with
      | nil => simp [pref]
      | cons a l => exact fun z hz ↦ safe _ hxs z (List.take_subset _ _ hz)
  constructor
  · intro i
    obtain ⟨B,sub,size,mat⟩ := test {i} 1 (by
      intro S sm
      obtain rfl : S = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨xs,hxs,hi⟩ := each i
      exact ⟨i,by simp,xs,hxs,hi,by simp⟩)
    have eq := eq_of_subset_of_card_le sub (by simpa using size.ge)
    exact eq ▸ mat
  · obtain ⟨B,_,size,mat⟩ := test univ 3 (by
      intro S sm
      obtain ⟨xs,hxs,off⟩ := cover S (by omega)
      obtain ⟨i,hi⟩ := heads xs hxs
      exact ⟨i,mem_univ _,xs,hxs,hi,off⟩)
    exact ⟨B,mat,size.ge⟩

open private last_network_visit from Erdos64.ExpanderSampleRoutes

/-- One choice of prefix lengths works for every matched pair of ports.
The two-root last-visit theorem can therefore be used at each such pair
with every remaining cycle vertex in its forbidden shore. -/
theorem common_sample_port_exits {V P : Type*} [DecidableEq V] [Fintype P]
    (G : SimpleGraph V) (root : P ↪ V) (ss : List (List V)) (k L : ℕ)
    (valid : ∀ xs ∈ ss, xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b))
    (heads : ∀ xs ∈ ss, ∃ i, xs.head? = some (root i))
    (each : ∀ i, ∃ xs ∈ ss, xs.head? = some (root i))
    (safe : ∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ univ.map root)
    (cover : ∀ S : Finset V, S.card ≤ 2 → ∃ xs ∈ ss, ∀ z ∈ xs, z ∉ S)
    (long : ∀ xs ∈ ss, k+1 < xs.length)
    (early : ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
      xs[s]? = some z ∧ ys[t]? = some z))
    (away : ∀ xs ∈ ss, ∀ t z, L < t → xs[t]? = some z →
      z ∉ (ss.map (List.take (k+2))).flatten) :
    ∃ cut : List V → ℕ,
      let I := samplePorts G root (ss.map fun xs ↦ xs.take (cut xs+1))
      (∀ i, I {i}) ∧ (∃ B, I B ∧ 3 ≤ B.card) ∧
      ∀ i j, i ≠ j → InPortTriple I i j →
        RoutedExits G (root i) (root j) (univ.map root \ {root i,root j}) k L ss := by
  classical
  choose pick hpick using (fun ws : {ws // ws ∈ ss} ↦
    last_network_visit ss k L long early away ws.val ws.property)
  let cut (xs : List V) := if h : xs ∈ ss then pick ⟨xs,h⟩ else 0
  have tips (xs) (hx : xs ∈ ss) : cut xs ≤ k+1 ∧ ∃ m ≤ L, k < m ∧ ∃ z,
      (xs.take (cut xs+1)).getLast? = some z ∧ xs[m]? = some z ∧
      ∀ t a, m < t → xs[t]? = some a → a ∉ (ss.map (List.take (k+2))).flatten := by
    simpa [cut,hx] using hpick ⟨xs,hx⟩
  have endOff (xs) (hx : xs ∈ ss) : ∃ z ∉ univ.map root,
      (xs.take (cut xs+1)).getLast? = some z := by
    obtain ⟨_,m,_,late,z,e,hit,_⟩ := tips xs hx
    refine ⟨z,safe xs hx z ?_,e⟩
    cases xs with
    | nil => simp at hit
    | cons a ws =>
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact List.mem_of_getElem? (by simpa using hit : ws[t]? = some z)
  obtain ⟨single,rank⟩ := samplePorts_at_prefixes G root ss cut valid heads each safe endOff cover
  refine ⟨cut,single,rank,?_⟩
  rintro i j ij ⟨B,matching,_,hi,hj⟩
  refine ⟨cut,?_,tips⟩
  let pref (xs : List V) := xs.take (cut xs+1)
  obtain ⟨ps,hp,qs,hq,ne,u,v,eu,ev,p,q,hp',hq',sep,sp,sq⟩ :=
    samplePorts_disjoint_routes G root (ss.map pref) matching hi hj ij
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hq
  refine ⟨xs,hxs,ys,hys,fun h ↦ ne (congrArg pref h),u,v,eu,ev,p,q,hp',hq',sep,?_,?_⟩
  · intro z hz mem
    obtain ⟨inK,off⟩ := mem_sdiff.mp mem
    rcases hz with h | h
    · rcases sp z h with rfl | h
      · exact off (by simp)
      · exact (mem_sdiff.mp h).2 inK
    · rcases sq z h with rfl | h
      · exact off (by simp)
      · exact (mem_sdiff.mp h).2 inK
  · intro z hz
    rcases hz with h | h
    · exact (sp z h).imp_right (fun h ↦ Or.inr (List.mem_toFinset.mp (mem_sdiff.mp h).1))
    · exact Or.inr ((sq z h).imp_right (fun h ↦ List.mem_toFinset.mp (mem_sdiff.mp h).1))

end Erdos64.ExpanderExactCycles
