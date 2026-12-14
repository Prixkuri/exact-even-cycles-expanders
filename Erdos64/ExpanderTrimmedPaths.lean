import Erdos64.ExpanderNetworkContacts
import Erdos64.GraphRouting

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

open private eraseStep eraseStep_head from Erdos64.ExpanderWalkWindows

variable {V : Type*} [DecidableEq V]

private theorem eraseStep_last {stack : List V} {u : V} (h : stack.getLast? = some u) (v : V) :
    (eraseStep stack v).getLast? = some u := by
  have head := eraseStep_head stack v
  unfold eraseStep at head ⊢
  by_cases mem : v ∈ stack
  · rw [if_pos mem] at head ⊢
    let p (w : V) := decide (w ≠ v)
    have ne : stack.dropWhile p ≠ [] := by intro eq; change (stack.dropWhile p).head? = _ at head; simp [eq] at head
    have eq := List.takeWhile_append_dropWhile (p := p) (l := stack)
    exact (List.getLast?_append_of_ne_nil (stack.takeWhile p) ne).symm.trans ((congrArg List.getLast? eq).trans h)
  · rw [if_neg mem]
    cases stack with
    | nil => simp at h
    | cons a xs => simpa using h

private theorem eraseStack_last (xs stack : List V) {u : V} (h : stack.getLast? = some u) :
    (xs.foldl eraseStep stack).getLast? = some u := by
  induction xs generalizing stack with
  | nil => exact h
  | cons v xs ih => exact ih _ (eraseStep_last h v)

theorem chronologicalErase_head (xs : List V) : (chronologicalErase xs).head? = xs.head? := by
  cases xs with
  | nil => rfl
  | cons v vs =>
    simpa [chronologicalErase,eraseStep] using eraseStack_last vs [v] (u := v) rfl

theorem chronologicalErase_last (xs : List V) : (chronologicalErase xs).getLast? = xs.getLast? := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v _ => simp [chronologicalErase,List.foldl_append,eraseStep_head]

namespace PackedClosingData

variable {n D P B Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData G D P B Q S)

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

open private walk_of_chain from Erdos64.GraphRouting

/-- Actual simple graph path extracted between the two extreme contacts.
The support identity records the precise segment for later arc replacements. -/
theorem exists_trimmed_path {xs} (leg : xs ∈ d.legs) (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D) :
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
  have rawChain : xs.IsChain (fun u v ↦ u = v ∨ G.Adj u v) := by
    simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
    rcases leg with rfl | rfl | rfl
    · exact d.valid.1.lazy_chain G dp cap
    · exact d.valid.2.1.lazy_chain G dp cap
    · exact d.valid.2.2.1.lazy_chain G dp cap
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

end PackedClosingData
end Erdos64.ExpanderExactCycles
