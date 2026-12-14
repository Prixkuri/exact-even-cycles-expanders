import Erdos64.ExpanderDegreeNetworkGeometry
import Erdos64.ExpanderCycleExchange

namespace Erdos64.ExpanderDegreeMoments.DegreePackedClosingData

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private walk_of_chain from Erdos64.GraphRouting
open private middle_index from Erdos64.ExpanderTrimmedArcs
open private ambient_arms from Erdos64.ExpanderSampleTheta
open private trim_split from Erdos64.ExpanderTrimmedOccurrences

variable {n P B D Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : DegreePackedClosingData G P B D Q S)

def legAt (i : Fin 3) := ![d.sample.first,d.sample.second,d.sample.third] i

theorem legAt_mem (i : Fin 3) : d.legAt i ∈ d.legs := by
  fin_cases i <;> simp [legAt,legs]

theorem legAt_injective : Function.Injective d.legAt := by
  have pairs : ¬anyPair (degreeCrossCollision G B D d.N) d.sample := fun h ↦
    d.avoids (Or.inr (Or.inr (Or.inl h)))
  have diff {xs ys : List (Fin n)} {u} (head : xs.head? = some u)
      (safe : ¬degreeCrossCollision G B D d.N xs ys) : xs ≠ ys := by
    rintro rfl
    have zero : xs[0]? = some u := by simpa [List.head?_eq_getElem?] using head
    exact safe ⟨0,by simp,0,by simp,u,u,zero,zero,Or.inl rfl⟩
  have ab := diff d.valid.1.2.1 (fun h ↦ pairs (Or.inl h))
  have ac := diff d.valid.1.2.1 (fun h ↦ pairs (Or.inr (Or.inl h)))
  have bc := diff d.valid.2.1.2.1 (fun h ↦ pairs (Or.inr (Or.inr h)))
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [legAt]

theorem route_initial {xs} (leg : xs ∈ d.legs) : ∃ x ∈ d.initialSet,(d.route xs)[0]? = some x := by
  have head : (d.route xs)[0]? = xs.head? := by
    rw [← List.head?_eq_getElem?,chronologicalErase_head]
    simp only [stoppedTrace,List.head?_eq_getElem?,List.getElem?_take_of_lt (Nat.zero_lt_succ _)]
  rw [head]
  have aIn : d.a ∈ d.sample.initialLeft := List.mem_of_mem_head? d.valid.2.2.2.1.1.2.1
  have bIn : d.b ∈ d.sample.initialLeft := List.mem_iff_getElem?.mpr ⟨_,d.valid.2.2.2.1.2⟩
  have cIn : d.c ∈ d.sample.initialRight := List.mem_iff_getElem?.mpr ⟨_,d.valid.2.2.2.2.1.2⟩
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
  rcases leg with rfl | rfl | rfl
  · exact ⟨_,mem_union_left _ (List.mem_toFinset.mpr aIn),d.valid.1.2.1⟩
  · exact ⟨_,mem_union_left _ (List.mem_toFinset.mpr bIn),d.valid.2.1.2.1⟩
  · exact ⟨_,mem_union_right _ (List.mem_toFinset.mpr cIn),d.valid.2.2.1.2.1⟩

theorem route_terminal {xs} (leg : xs ∈ d.legs) : ∃ x ∈ d.terminalSet,(d.route xs)[d.target]? = some x := by
  obtain ⟨_,hs,len,_⟩ := d.packed xs leg
  change d.stop xs ≤ d.N-d.L at hs
  change (d.route xs).length = d.target+1 at len
  have size := d.leg_length leg
  have ht : d.stop xs < xs.length := by omega
  have last : (d.route xs)[d.target]? = xs[d.stop xs]? := by
    rw [← show (d.route xs).length-1 = d.target by omega,← List.getLast?_eq_getElem?,chronologicalErase_last,
      List.getLast?_eq_getElem?]
    simp [stoppedTrace,List.length_take,Nat.min_eq_left (Nat.succ_le_of_lt ht)]
  let x := xs[d.stop xs]
  have eq : xs[d.stop xs]? = some x := List.getElem?_eq_getElem ht
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨xs,leg,_,le_rfl,Nat.le_add_right ..,eq⟩)⟩,last.trans eq⟩

theorem trim_indices {xs} (leg : xs ∈ d.legs) :
    ∃ a b : ℕ, a < b ∧ b ≤ d.target ∧ a ≤ d.L ∧ d.target-b ≤ d.L ∧ d.target-2*d.L ≤ b-a ∧
      (∃ x ∈ d.initialSet,(d.route xs)[a]? = some x) ∧ (∃ x ∈ d.terminalSet,(d.route xs)[b]? = some x) ∧
      ∀ j,a < j → j < b → ∀ x,(d.route xs)[j]? = some x → x ∉ d.initialSet ∧ x ∉ d.terminalSet :=
  exists_trim_indices _ _ _ ((Nat.le_add_left ..).trans_lt d.margin) (d.route_initial leg)
    (d.route_terminal leg) (fun _ _ _ hx atx ↦ (d.contact_bounds leg atx).1 hx)
    (fun _ _ _ hx atx ↦ (d.contact_bounds leg atx).2 hx)

/-- Actual simple graph path extracted between the two extreme contacts.
The support identity records the precise segment for later arc replacements. -/
theorem exists_trimmed_path {xs} (leg : xs ∈ d.legs) :
    ∃ (a b : ℕ) (x y : Fin n) (p : G.Walk x y), a < b ∧ b ≤ d.target ∧ a ≤ d.L ∧ d.target-b ≤ d.L ∧
      x ∈ d.initialSet ∧ y ∈ d.terminalSet ∧ p.IsPath ∧ p.length = b-a ∧
      d.target-2*d.L ≤ p.length ∧ p.support = ((d.route xs).drop a).take (b-a+1) ∧
      ∀ z ∈ p.support,z ≠ x → z ≠ y → z ∉ d.initialSet ∧ z ∉ d.terminalSet := by
  obtain ⟨a,b,ab,bm,al,bl,lb,⟨x,xU,hx⟩,⟨y,yW,hy⟩,interior⟩ := d.trim_indices leg
  let route := d.route xs
  let seg := (route.drop a).take (b-a+1)
  have len : route.length = d.target+1 := (d.packed xs leg).2.2.1
  have size : seg.length = b-a+1 := by simp only [seg,List.length_take,List.length_drop,len]; omega
  have index (j) (hj : j ≤ b-a) : seg[j]? = route[a+j]? := by
    rw [List.getElem?_take_of_lt (by omega : j < b-a+1),List.getElem?_drop]
  have head : seg.head? = some x := by simpa [List.head?_eq_getElem?] using (index 0 (by omega)).trans (by simpa using hx)
  have last : seg.getLast? = some y := by
    rw [List.getLast?_eq_getElem?,size,Nat.add_sub_cancel,index _ le_rfl,show a+(b-a) = b by omega]
    exact hy
  have rawChain := d.leg_chain leg
  have chain : seg.IsChain G.Adj := ((chronologicalErase_chain G _ (rawChain.take _)).drop a).take _
  have nd : seg.Nodup := (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup (chronologicalErase_nodup _))
  obtain ⟨p,sp⟩ : ∃ p : G.Walk x y,p.support = seg := by
    cases he : seg with
    | nil => simp [he] at head
    | cons u us =>
      have ux : u = x := by simpa [he] using head
      subst u
      exact walk_of_chain x y us (he ▸ chain) (he ▸ last)
  have plen := p.length_support
  rw [sp,size] at plen
  refine ⟨a,b,x,y,p,ab,bm,al,bl,xU,yW,(Walk.isPath_def p).2 (sp ▸ nd),by omega,by omega,sp,?_⟩
  intro z mem zx zy
  rw [sp] at mem
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have jl := (List.getElem?_eq_some_iff.mp hj).1
  have atz := (index j (by omega)).symm.trans hj
  have left : a < a+j := by
    by_contra! h
    have eq : a+j = a := by omega
    exact zx (Option.some.inj ((eq ▸ atz).symm.trans hx))
  have right : a+j < b := by
    by_contra! h
    have eq : a+j = b := by omega
    exact zy (Option.some.inj ((eq ▸ atz).symm.trans hy))
  exact interior _ left right z atz

structure TrimmedLeg (i : Fin 3) where
  first : ℕ
  last : ℕ
  start : (d.initialSet : Set (Fin n))
  finish : (d.terminalSet : Set (Fin n))
  path : G.Walk start.val finish.val
  simple : path.IsPath
  ordered : first < last
  last_le : last ≤ d.target
  exact_length : path.length = last-first
  lower : d.target-2*d.L ≤ path.length
  support_eq : path.support = ((d.route (d.legAt i)).drop first).take (last-first+1)
  contact : ∀ z ∈ path.support,(z ∈ d.initialSet → z = start.val) ∧ (z ∈ d.terminalSet → z = finish.val)

noncomputable def trimmedLeg (i : Fin 3) : d.TrimmedLeg i := by
  apply Classical.choice
  obtain ⟨a,b,x,y,p,ab,bt,_,_,hx,hy,simple,len,lower,sp,off⟩ :=
    d.exists_trimmed_path (d.legAt_mem i)
  refine ⟨⟨a,b,⟨x,hx⟩,⟨y,hy⟩,p,simple,ab,bt,len,lower,sp,?_⟩⟩
  intro z hz
  constructor
  · intro hu
    by_contra ne
    have zy : z ≠ y := fun eq ↦ Finset.disjoint_left.mp d.networks_disjoint hu (eq ▸ hy)
    exact (off z hz ne zy).1 hu
  · intro hw
    by_contra ne
    have zx : z ≠ x := fun eq ↦ Finset.disjoint_left.mp d.networks_disjoint (eq ▸ hx) hw
    exact (off z hz zx ne).2 hw

theorem TrimmedLeg.support_subset {i} (a : d.TrimmedLeg i) : a.path.support ⊆ d.legAt i := by
  rw [a.support_eq]
  exact (List.take_sublist ..).subset.trans ((List.drop_sublist ..).subset.trans
    ((chronologicalErase_sublist _).subset.trans (List.take_sublist ..).subset))

theorem trimmed_disjoint {i j} (a : d.TrimmedLeg i) (b : d.TrimmedLeg j) (ne : i ≠ j) :
    a.path.support.Disjoint b.path.support := by
  have dis := d.legs_disjoint (d.legAt_mem i) (d.legAt_mem j) (fun eq ↦ ne (d.legAt_injective eq))
  exact List.disjoint_left.mpr (fun _ hx hy ↦ List.disjoint_left.mp dis (a.support_subset d hx) (b.support_subset d hy))

/-- The comparison uses a single increasing embedding for both boundary
contacts and all vertices of the retained arc. -/
theorem arc_strictly_between {xs} (leg : xs ∈ d.legs) {a b : ℕ} {x y : Fin n}
    (ha : (d.route xs)[a]? = some x) (hb : (d.route xs)[b]? = some y)
    (hx : x ∈ d.initialSet) (hy : y ∈ d.terminalSet)
    {j s : ℕ} (early : j ∈ earlyStarts (P/10) d.L B d.k) {u : Fin n}
    (w : ArcWitness G u B s) (tail l r : List (Fin n))
    (start : (xs.drop (j+d.k)).head? = some u)
    (raw : xs = xs.take (j+d.k) ++ w.short.support ++ tail)
    (path : d.route xs = l ++ w.short.support ++ r) :
    a < l.length ∧ l.length+w.short.support.length ≤ b := by
  obtain ⟨f,embed⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp
    (chronologicalErase_sublist (d.stoppedTrace xs))
  have time {i z} (hz : (d.route xs)[i]? = some z) :
      f i ≤ d.stop xs ∧ xs[f i]? = some z := by
    have eq := (embed i).symm.trans hz
    have lt := (List.getElem?_eq_some_iff.mp eq).1
    change f i < (xs.take (d.stop xs+1)).length at lt
    rw [List.length_take] at lt
    exact ⟨by omega,(List.getElem?_take_of_lt (by omega : f i < d.stop xs+1)).symm.trans eq⟩
  obtain ⟨ta,ea⟩ := time ha
  obtain ⟨tb,eb⟩ := time hb
  have left := (d.raw_contact_times leg ta ea).1 hx
  have right := (d.raw_contact_times leg tb eb).2 hy
  have first := (List.getElem?_eq_some_iff.mp (by simpa using start : xs[j+d.k]? = some u)).1
  have prelen : (xs.take (j+d.k)).length = j+d.k := by simp [first.le]
  have ⟨elo,ehi⟩ := d.early j early
  have budget := w.length_bound
  have enough := (d.packed xs leg).1
  change d.target ≤ d.stop xs at enough
  have margin : P/10+2*d.L < d.target := d.margin
  have middle (h : ℕ) (hh : h < w.short.support.length) : a < l.length+h ∧ l.length+h < b := by
    let z := w.short.support[h]
    have atRaw : xs[j+d.k+h]? = some z := by
      conv_lhs => rw [raw]
      simpa only [prelen] using (middle_index (xs.take (j+d.k)) w.short.support tail hh).trans
        (List.getElem?_eq_getElem hh)
    have atPath : (d.route xs)[l.length+h]? = some z := by
      rw [path,middle_index _ _ _ hh,List.getElem?_eq_getElem hh]
    obtain ⟨_,atTime⟩ := time atPath
    have g1 := d.repeated_vertex_gap leg atTime atRaw
    have g2 := d.repeated_vertex_gap leg atRaw atTime
    rw [w.short.length_support] at hh
    exact ⟨f.lt_iff_lt.mp (by omega),f.lt_iff_lt.mp (by omega)⟩
  have firstPos := middle 0 (by rw [w.short.length_support]; omega)
  have lastPos := middle w.short.length (by rw [w.short.length_support]; omega)
  rw [w.short.length_support]
  omega

theorem connecting_arms
    (a b c : (d.initialSet : Set (Fin n))) (u v w : (d.terminalSet : Set (Fin n))) :
    ∃ (left : ThreeArms (G.induce _) a b c) (right : ThreeArms (G.induce _) u v w),
      left.first.length + left.second.length + left.third.length ≤ 4*d.L ∧
      right.first.length + right.second.length + right.third.length ≤ 7*d.L := by
  obtain ⟨left⟩ := exists_three_arms (d.initial_connected) a b c
  obtain ⟨right⟩ := exists_three_arms (d.terminal_connected) u v w
  have hl := left.length_bound
  have hr := right.length_bound
  change _ < Fintype.card ↥d.initialSet at hl
  change _ < Fintype.card ↥d.terminalSet at hr
  rw [Fintype.card_coe] at hl hr
  have := d.initial_card
  have := d.terminal_card
  exact ⟨left,right,by omega,by omega⟩

/-- The route supports retain the decomposition through each chosen trimmed leg. -/
theorem sample_theta (large : 2 ≤ d.target-2*d.L)
    (seg : ∀ i,d.TrimmedLeg i) :
    ∃ (T : Theta G) (left : ∀ i,G.Walk T.left (seg i).start.val)
        (right : ∀ i,G.Walk (seg i).finish.val T.right),
      (∀ i,∀ z ∈ (left i).support,z ∈ d.initialSet) ∧
      (∀ i,∀ z ∈ (right i).support,z ∈ d.terminalSet) ∧
      (∀ i,(T.route i).support = (((left i).append (seg i).path).append (right i)).support) ∧
      ∀ i j,i ≠ j →
        2*(d.target-2*d.L) ≤ (T.route i).length + (T.route j).length ∧
        (T.route i).length + (T.route j).length ≤ 2*d.target + 11*d.L := by
  let a i := (seg i).start
  let b i := (seg i).finish
  obtain ⟨A,B',hA,hB⟩ := d.connecting_arms (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  obtain ⟨p,hp,inp,meetp,lenp⟩ := ambient_arms d.initialSet a A
  obtain ⟨q,hq,inq,meetq,lenq⟩ := ambient_arms d.terminalSet b B'
  let r i := (q i).reverse
  have inr i z (h : z ∈ (r i).support) : z ∈ d.terminalSet :=
    inq i z (by simpa [r,Walk.support_reverse] using h)
  obtain ⟨T,e,f,spec⟩ := splice_theta (U := (d.initialSet : Set _)) (W := (d.terminalSet : Set _))
    (Finset.disjoint_coe.mpr d.networks_disjoint) p (fun i ↦ (seg i).path) r hp
    (fun i ↦ (seg i).simple) (fun i ↦ (hq i).reverse) inp inr (fun i ↦ (seg i).contact)
    meetp (fun i j ne z h k ↦ meetq i j ne z (by simpa [r,Walk.support_reverse] using h)
      (by simpa [r,Walk.support_reverse] using k))
    (fun i j ne ↦ d.trimmed_disjoint _ _ ne) (fun i ↦ large.trans (seg i).lower)
  refine ⟨T,fun i ↦ (p i).copy e.symm rfl,fun i ↦ (r i).copy rfl f.symm,?_,?_,?_,?_⟩
  · simpa only [Walk.support_copy] using inp
  · simpa only [Walk.support_copy] using inr
  · intro i
    simpa only [Walk.support_append,Walk.support_copy] using (spec i).1
  · intro i j ne
    have h₁ := (A.arm_pair_length i j ne).trans hA
    have h₂ := (B'.arm_pair_length i j ne).trans hB
    have lower i := (seg i).lower
    have upper i : (seg i).path.length ≤ d.target := by
      rw [(seg i).exact_length]; exact (Nat.sub_le ..).trans (seg i).last_le
    rw [(spec i).2,(spec j).2]
    simp only [r,Walk.length_reverse,lenp,lenq]
    have := lower i
    have := lower j
    have := upper i
    have := upper j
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
  obtain ⟨j,hj,w,tail,l,r,cap,_,start,_,raw,path,avoid⟩ := item
  obtain ⟨ha,hb⟩ := seg.at_endpoints d
  obtain ⟨lo,hi⟩ := d.arc_strictly_between leg ha hb seg.start.property seg.finish.property
    hj w tail l r start raw path
  change d.route (d.legAt i) = _ at path
  change (d.route (d.legAt i)).length = d.target+1 at len
  have endlt : seg.last < (l++w.short.support++r).length := by rw [← path,len]; exact Nat.lt_succ_of_le seg.last_le
  obtain ⟨l',r',split,ln,rn,ls,rs⟩ := trim_split _ _ _ lo hi endlt
  obtain ⟨ini,term,other⟩ := d.arc_avoids_networks leg hj w cap (by simpa using start)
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

end Erdos64.ExpanderDegreeMoments.DegreePackedClosingData
