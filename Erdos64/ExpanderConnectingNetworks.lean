import Erdos64.ExpanderArcClearance

namespace Erdos64.ExpanderExactCycles.PackedClosingData

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private theorem chain_from_head (U : Finset V) {r : V} {ws : List V}
    (inside : ∀ z ∈ r::ws, z ∈ U) (chain : (r::ws).IsChain (fun x y ↦ x = y ∨ G.Adj x y))
    {z} (hz : z ∈ r::ws) :
    (G.induce (U : Set V)).Reachable ⟨r,inside _ (by simp)⟩ ⟨z,inside _ hz⟩ := by
  induction ws generalizing r with
  | nil =>
    obtain rfl : z = r := by simpa using hz
    exact Reachable.rfl
  | cons v ws ih =>
    rcases List.mem_cons.mp hz with rfl | tail
    · exact Reachable.rfl
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp chain
    have sub : ∀ x ∈ v::ws,x ∈ U := fun x hx ↦ inside x (List.mem_cons_of_mem _ hx)
    have last := ih sub rest tail
    rcases step with rfl | edge
    · exact last
    · exact (Adj.reachable (G := G.induce (U : Set V)) (u := ⟨r,_⟩) (v := ⟨v,_⟩) edge).trans last

private theorem bridge_reaches {n D t : ℕ} {J : SimpleGraph (Fin n)} {u v : Fin n} {xs}
    {U : Finset (Fin n)} (valid : BridgeFromTo (lazyKernel J D) t u v xs)
    (dp : 0 < D) (cap : ∀ x,J.degree x ≤ D) (inside : ∀ z ∈ xs,z ∈ U) {z} (hz : z ∈ xs) :
    (J.induce (U : Set (Fin n))).Reachable ⟨u,inside _ (List.mem_of_mem_head? valid.1.2.1)⟩ ⟨z,inside _ hz⟩ := by
  have chain := valid.1.lazy_chain J dp cap
  have head := valid.1.2.1
  cases xs with
  | nil => simp at head
  | cons r ws =>
    obtain rfl : r = u := by simpa using head
    exact chain_from_head U inside chain hz

variable {n D P B Q : ℕ} {J : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData J D P B Q S)

theorem initial_connected (dp : 0 < D) (cap : ∀ x,J.degree x ≤ D) :
    (J.induce (d.initialSet : Set (Fin n))).Preconnected := by
  have left := d.valid.2.2.2.1
  have right := d.valid.2.2.2.2.1
  have inclL : ∀ z ∈ d.sample.initialLeft, z ∈ d.initialSet := fun _ h ↦
    mem_union_left _ (List.mem_toFinset.mpr h)
  have inclR : ∀ z ∈ d.sample.initialRight, z ∈ d.initialSet := fun _ h ↦
    mem_union_right _ (List.mem_toFinset.mpr h)
  let a : (d.initialSet : Set (Fin n)) := ⟨d.a,inclL _ (List.mem_of_mem_head? left.1.2.1)⟩
  have root (x : (d.initialSet : Set (Fin n))) : (J.induce _).Reachable a x := by
    rcases mem_union.mp x.property with h | h
    · exact bridge_reaches left dp cap inclL (List.mem_toFinset.mp h)
    · exact bridge_reaches right dp cap inclR (List.mem_toFinset.mp h)
  exact fun x y ↦ (root x).symm.trans (root y)

private theorem shared_card [DecidableEq V] {A B : Finset V} {x : V} (ha : x ∈ A) (hb : x ∈ B) :
    (A ∪ B).card+1 ≤ A.card+B.card := by
  have pos := card_pos.mpr (show (A ∩ B).Nonempty from ⟨x,mem_inter.mpr ⟨ha,hb⟩⟩)
  have := card_union_add_card_inter A B
  omega

theorem initial_card : d.initialSet.card ≤ 4*d.L+1 := by
  have l := d.valid.2.2.2.1.1
  have r := d.valid.2.2.2.2.1.1
  have count := shared_card (List.mem_toFinset.mpr (List.mem_of_mem_head? l.2.1))
    (List.mem_toFinset.mpr (List.mem_of_mem_head? r.2.1))
  have bl := (List.toFinset_card_le _).trans l.1.le
  have br := (List.toFinset_card_le _).trans r.1.le
  change (d.sample.initialLeft.toFinset ∪ d.sample.initialRight.toFinset).card ≤ _
  omega

private theorem chain_between (U : Finset V) {xs : List V} (inside : ∀ z ∈ xs,z ∈ U)
    (chain : xs.IsChain (fun x y ↦ x = y ∨ G.Adj x y)) {x y} (hx : x ∈ xs) (hy : y ∈ xs) :
    (G.induce (U : Set V)).Reachable ⟨x,inside _ hx⟩ ⟨y,inside _ hy⟩ := by
  cases xs with
  | nil => simp at hx
  | cons r ws => exact (chain_from_head U inside chain hx).symm.trans (chain_from_head U inside chain hy)

noncomputable abbrev extension (xs : List (Fin n)) := (xs.drop (d.stop xs)).take (d.L+1)

theorem extension_mem {xs} {z : Fin n} : z ∈ d.extension xs ↔
    ∃ e,d.stop xs ≤ e ∧ e ≤ d.stop xs+d.L ∧ xs[e]? = some z := by
  constructor
  · intro mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    change j < ((xs.drop _).take _).length at lt
    rw [List.length_take] at lt
    rw [List.getElem?_take_of_lt (by omega : j < d.L+1),List.getElem?_drop] at hj
    exact ⟨_,by omega,by omega,hj⟩
  · rintro ⟨e,lo,hi,he⟩
    apply List.mem_iff_getElem?.mpr
    refine ⟨e-d.stop xs,?_⟩
    rw [List.getElem?_take_of_lt (by omega : e-d.stop xs < d.L+1),List.getElem?_drop,
      Nat.add_sub_of_le lo]
    exact he

private theorem endpoint_in_extension {xs} (leg : xs ∈ d.legs) (v : Fin n) :
    extendedEndpoint d.target (d.N-d.L) d.L xs v ∈ d.extension xs := by
  have hs := (d.packed xs leg).2.1
  change d.stop xs ≤ d.N-d.L at hs
  have len := d.leg_length leg
  have room := d.room
  have lt : d.stop xs+d.L < xs.length := by omega
  apply d.extension_mem.mpr
  refine ⟨_,Nat.le_add_right (d.stop xs) d.L,le_rfl,?_⟩
  unfold extendedEndpoint
  change xs[d.stop xs+d.L]? = some ((xs.take (d.stop xs+d.L+1)).getLastD v)
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left (by omega),
    Nat.add_sub_cancel,List.getElem?_take_of_lt (by omega),List.getElem?_eq_getElem lt]
  rfl

theorem terminal_connected (dp : 0 < D) (cap : ∀ x,J.degree x ≤ D) :
    (J.induce (d.terminalSet : Set (Fin n))).Preconnected := by
  let E := extendedEndpoint (V := Fin n) d.target (d.N-d.L) d.L
  have left := d.valid.2.2.2.2.2.1
  have right := d.valid.2.2.2.2.2.2
  have il : ∀ z ∈ d.sample.terminalLeft,z ∈ d.terminalSet := fun z h ↦
    mem_filter.mpr ⟨mem_univ _,Or.inl h⟩
  have ir : ∀ z ∈ d.sample.terminalRight,z ∈ d.terminalSet := fun z h ↦
    mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl h)⟩
  let a : (d.terminalSet : Set (Fin n)) := ⟨E d.sample.first d.a,il _ (List.mem_of_mem_head? left.1.2.1)⟩
  have ext {xs} (leg : xs ∈ d.legs) {v} (ep : E xs v ∈ d.sample.terminalLeft ∨ E xs v ∈ d.sample.terminalRight)
      (chain : xs.IsChain (fun x y ↦ x = y ∨ J.Adj x y)) {z} (hx : z ∈ d.extension xs) :
      ∃ hz : z ∈ d.terminalSet,(J.induce _).Reachable a ⟨z,hz⟩ := by
    have inside : ∀ z ∈ d.extension xs,z ∈ d.terminalSet := fun z h ↦
      mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨xs,leg,d.extension_mem.mp h⟩)⟩
    have part := chain_between _ inside ((chain.drop _).take _) (d.endpoint_in_extension leg v) hx
    refine ⟨inside _ hx,?_⟩
    rcases ep with h | h
    · exact (bridge_reaches left dp cap il h).trans part
    · exact (bridge_reaches right dp cap ir h).trans part
  have root (z : (d.terminalSet : Set (Fin n))) : (J.induce _).Reachable a z := by
    rcases (mem_filter.mp z.property).2 with h | h | ⟨xs,leg,h⟩
    · exact bridge_reaches left dp cap il h
    · exact bridge_reaches right dp cap ir h
    have hx := d.extension_mem.mpr h
    have casesLeg := leg
    simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at casesLeg
    rcases casesLeg with rfl | rfl | rfl
    · exact (ext leg (Or.inl (List.mem_of_mem_head? left.1.2.1)) (d.valid.1.lazy_chain J dp cap) hx).choose_spec
    · exact (ext leg (Or.inl (List.mem_iff_getElem?.mpr ⟨_,left.2⟩)) (d.valid.2.1.lazy_chain J dp cap) hx).choose_spec
    · exact (ext leg (Or.inr (List.mem_iff_getElem?.mpr ⟨_,right.2⟩)) (d.valid.2.2.1.lazy_chain J dp cap) hx).choose_spec
  exact fun x y ↦ (root x).symm.trans (root y)

theorem terminal_card : d.terminalSet.card ≤ 7*d.L+1 := by
  let A := d.sample.terminalLeft.toFinset
  let B' := d.sample.terminalRight.toFinset
  let X := (d.extension d.sample.first).toFinset
  let Y := (d.extension d.sample.second).toFinset
  let Z := (d.extension d.sample.third).toFinset
  have l := d.valid.2.2.2.2.2.1
  have r := d.valid.2.2.2.2.2.2
  have a := List.mem_toFinset.mpr (List.mem_of_mem_head? l.1.2.1)
  have b := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨_,l.2⟩)
  have c := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨_,r.2⟩)
  have ax := List.mem_toFinset.mpr (d.endpoint_in_extension (xs := d.sample.first) (by simp [legs]) d.a)
  have by' := List.mem_toFinset.mpr (d.endpoint_in_extension (xs := d.sample.second) (by simp [legs]) d.b)
  have cz := List.mem_toFinset.mpr (d.endpoint_in_extension (xs := d.sample.third) (by simp [legs]) d.c)
  have h₁ : (A ∪ B').card+1 ≤ A.card+B'.card :=
    shared_card a (List.mem_toFinset.mpr (List.mem_of_mem_head? r.1.2.1))
  have h₂ : (A ∪ B' ∪ X).card+1 ≤ (A ∪ B').card+X.card := shared_card (mem_union_left _ a) ax
  have h₃ : (A ∪ B' ∪ X ∪ Y).card+1 ≤ (A ∪ B' ∪ X).card+Y.card :=
    shared_card (mem_union_left _ (mem_union_left _ b)) by'
  have h₄ : (A ∪ B' ∪ X ∪ Y ∪ Z).card+1 ≤ (A ∪ B' ∪ X ∪ Y).card+Z.card :=
    shared_card (mem_union_left _ (mem_union_left _ (mem_union_right _ c))) cz
  have ext (xs) : (d.extension xs).toFinset.card ≤ d.L+1 :=
    (List.toFinset_card_le _).trans (by simp [extension])
  have la : A.card ≤ 2*d.L+1 := (List.toFinset_card_le _).trans l.1.1.le
  have lb : B'.card ≤ 2*d.L+1 := (List.toFinset_card_le _).trans r.1.1.le
  have lx : X.card ≤ d.L+1 := ext _
  have ly : Y.card ≤ d.L+1 := ext _
  have lz : Z.card ≤ d.L+1 := ext _
  have sub : d.terminalSet ⊆ A ∪ B' ∪ X ∪ Y ∪ Z := by
    intro x hx
    simp only [mem_union]
    rcases (mem_filter.mp hx).2 with h | h | ⟨xs,leg,h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_toFinset.mpr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_toFinset.mpr h))))
    have e := List.mem_toFinset.mpr (d.extension_mem.mpr h)
    simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
    rcases leg with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inr e))
    · exact Or.inl (Or.inr e)
    · exact Or.inr e
  have := card_le_card sub
  omega

end Erdos64.ExpanderExactCycles.PackedClosingData

