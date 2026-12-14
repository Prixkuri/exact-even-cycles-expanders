import Erdos64.ExpanderSampleTheta

namespace Erdos64.ExpanderExactCycles.PackedClosingData

open SimpleGraph Finset
open scoped Classical
variable {n D P B Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData G D P B Q S)

private theorem trim_split {V : Type*} (l p r : List V) {a b : ℕ}
    (left : a < l.length) (right : l.length+p.length ≤ b) (endlt : b < (l++p++r).length) :
    ∃ l' r' : List V, ((l++p++r).drop a).take (b-a+1) = l'++p++r' ∧
      l' ≠ [] ∧ r' ≠ [] ∧ l' ⊆ l ∧ r' ⊆ r := by
  let k := b-a+1-((l.drop a).length+p.length)
  have len := List.length_drop (i := a) (l := l)
  have room : ((l.drop a)++p).length ≤ b-a+1 := by simp; omega
  refine ⟨l.drop a,r.take k,?_,?_,?_,(List.drop_sublist ..).subset,(List.take_sublist ..).subset⟩
  · rw [List.append_assoc,List.drop_append_of_le_length left.le,← List.append_assoc,List.take_append,
      List.take_of_length_le room]
    simp [k]
  · intro h; have := congrArg List.length h; simp at this; omega
  · intro h
    have := congrArg List.length h
    simp only [List.length_take,List.length_nil] at this
    simp only [List.length_append] at endlt
    dsimp [k] at this
    omega

theorem TrimmedLeg.at_endpoints {i} (seg : d.TrimmedLeg i) :
    (d.route (d.legAt i))[seg.first]? = some seg.start.val ∧
    (d.route (d.legAt i))[seg.last]? = some seg.finish.val := by
  have ord := seg.ordered
  have idx (j) (hj : j ≤ seg.last-seg.first) :
      seg.path.support[j]? = (d.route (d.legAt i))[seg.first+j]? := by
    rw [seg.support_eq,List.getElem?_take_of_lt (by omega : j < seg.last-seg.first+1),List.getElem?_drop]
  have first := idx 0 (Nat.zero_le _)
  have last := idx seg.path.length (by rw [seg.exact_length])
  rw [← seg.path.getVert_eq_support_getElem? le_rfl,Walk.getVert_length,seg.exact_length,
    Nat.add_sub_of_le ord.le] at last
  rw [← seg.path.getVert_eq_support_getElem? (Nat.zero_le _),Walk.getVert_zero,Nat.add_zero] at first
  exact ⟨first.symm,last.symm⟩

/-- The witnesses on a single trimmed leg retain all requested multiplicities.
Both the head and tail portions outside each short arc are nonempty. -/
theorem trimmed_occurrences {i} (seg : d.TrimmedLeg i) :
    ∃ roots : List (Fin n),
      List.Forall₂ (fun s u ↦ ∃ w : ArcWitness G u B s, ∃ l r : List (Fin n),
        seg.path.support = l++w.short.support++r ∧ l ≠ [] ∧ r ≠ [] ∧
        (∀ v ∈ l++r,v ∉ w.region) ∧
        Disjoint (w.routeVertices G) d.initialSet ∧ Disjoint (w.routeVertices G) d.terminalSet ∧
        ∀ j,i ≠ j → Disjoint (w.routeVertices G) (d.legAt j).toFinset)
        (repeatedRequests S (Q*(d.L+1))) roots ∧
      roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v) := by
  have leg := d.legAt_mem i
  obtain ⟨_,_,len,roots,typed,sep⟩ := d.packed _ leg
  refine ⟨roots,typed.imp ?_,sep⟩
  intro s u item
  obtain ⟨j,hj,w,tail,l,r,start,_,raw,path,avoid⟩ := item
  obtain ⟨ha,hb⟩ := seg.at_endpoints d
  obtain ⟨lo,hi⟩ := d.arc_strictly_between leg ha hb seg.start.property seg.finish.property
    hj w tail l r start raw path
  change d.route (d.legAt i) = _ at path
  change (d.route (d.legAt i)).length = d.target+1 at len
  have endlt : seg.last < (l++w.short.support++r).length := by rw [← path,len]; exact Nat.lt_succ_of_le seg.last_le
  obtain ⟨l',r',split,ln,rn,ls,rs⟩ := trim_split _ _ _ lo hi endlt
  obtain ⟨ini,term,other⟩ := d.arc_avoids_networks leg hj w (by simpa using start)
  refine ⟨w,l',r',seg.support_eq.trans (path ▸ split),ln,rn,?_,ini,term,?_⟩
  · intro v hv
    exact avoid _ (List.mem_append.mpr ((List.mem_append.mp hv).imp (fun h ↦ ls h) (fun h ↦ rs h)))
  · intro k ne
    exact other _ (d.legAt_mem _) (fun eq ↦ ne (d.legAt_injective eq))

/-- All switches can be taken from the forward leg of a pair cycle. -/
theorem pair_cycle_occurrences (T : Theta G) (seg : ∀ i,d.TrimmedLeg i)
    (left : ∀ i,G.Walk T.left (seg i).start.val) (right : ∀ i,G.Walk (seg i).finish.val T.right)
    (ls : ∀ i,∀ z ∈ (left i).support,z ∈ d.initialSet)
    (rs : ∀ i,∀ z ∈ (right i).support,z ∈ d.terminalSet)
    (spec : ∀ i,(T.route i).support = (((left i).append (seg i).path).append (right i)).support)
    {i j : Fin 3} (ne : i ≠ j) :
    ∃ roots : List (Fin n), List.Forall₂ (fun s u ↦ ∃ w : ArcWitness G u B s, ∃ l r : List (Fin n),
      ((T.route i).append (T.route j).reverse).support = l++w.short.support++r ∧
      l ≠ [] ∧ r ≠ [] ∧ ∀ v ∈ l++r,v ∉ w.routeVertices G)
      (repeatedRequests S (Q*(d.L+1))) roots ∧
      roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v) := by
  obtain ⟨roots,types,sep⟩ := d.trimmed_occurrences (seg i)
  refine ⟨roots,types.imp ?_,sep⟩
  intro s u occ
  obtain ⟨w,l,r,mid,ln,rn,off,ini,term,other⟩ := occ
  let pre := (left i).support.dropLast
  let post := (right i).support.tail
  let back := (T.route j).reverse.support.tail
  have outside {v} (h : v ∈ l++r) : v ∉ w.routeVertices G := by
    intro hv
    apply off _ h
    rcases mem_union.mp hv with h | h
    · exact w.short_inside _ (List.mem_toFinset.mp h)
    · exact w.long_inside _ (List.mem_toFinset.mp h)
  have noL {k v} (h : v ∈ (left k).support) : v ∉ w.routeVertices G :=
    fun hv ↦ Finset.disjoint_left.mp ini hv (ls _ _ h)
  have noR {k v} (h : v ∈ (right k).support) : v ∉ w.routeVertices G :=
    fun hv ↦ Finset.disjoint_left.mp term hv (rs _ _ h)
  have noBack {v} (h : v ∈ back) : v ∉ w.routeVertices G := by
    have onj : v ∈ (T.route j).support := by simpa [Walk.support_reverse] using List.mem_of_mem_tail h
    rw [spec,Walk.mem_support_append_iff,Walk.mem_support_append_iff] at onj
    rcases onj with (h | h) | h
    · exact noL h
    · exact fun hv ↦ Finset.disjoint_left.mp (other j ne) hv (List.mem_toFinset.mpr ((seg j).support_subset d h))
    · exact noR h
  refine ⟨w,pre++l,r++post++back,?_,by simp [ln],by simp [rn],?_⟩
  · rw [Walk.support_append,spec,Walk.support_append,Walk.support_append_eq_support_dropLast_append,mid]
    simp [pre,post,back,List.append_assoc]
  · intro v h
    simp only [List.mem_append] at h
    rcases h with (h | h) | ((h | h) | h)
    · exact noL (List.dropLast_subset _ h)
    · exact outside (List.mem_append_left _ h)
    · exact outside (List.mem_append_right _ h)
    · exact noR (List.mem_of_mem_tail h)
    · exact noBack h

end Erdos64.ExpanderExactCycles.PackedClosingData


