import Erdos64.ExpanderTrimmedOccurrences
import Erdos64.BipartiteProjection

namespace Erdos64.ExpanderExactCycles
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem support_head {x y} (p : G.Walk x y) : p.support.head? = some x := by
  simp [List.head?_eq_some_head p.support_ne_nil,p.head_support]

private theorem support_last {x y} (p : G.Walk x y) : p.support.getLast? = some y := by
  simp [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]

open private walk_of_chain from Erdos64.GraphRouting

/-- Replace an internal contiguous short arc while preserving the full ordered
support outside it, including the two copies of the pole. -/
theorem replace_cycle_arc {x u : V} {B s : ℕ} (C : G.Walk x x) (hc : C.IsCycle)
    (w : ArcWitness G u B s) (l r : List V) (ln : l ≠ []) (rn : r ≠ [])
    (eq : C.support = l++w.short.support++r) (off : ∀ z ∈ l++r,z ∉ w.routeVertices G) :
    ∃ C' : G.Walk x x,C'.IsCycle ∧ C'.support = l++w.long.support++r ∧ C'.length = C.length+s := by
  cases l with
  | nil => contradiction
  | cons z ls =>
    have head := support_head C
    rw [eq] at head
    obtain rfl : z = x := by simpa using head
    have chain := C.isChain_adj_support
    rw [eq] at chain
    obtain ⟨old,hr,joinR⟩ := List.isChain_append.mp chain
    obtain ⟨hl,_,joinL⟩ := List.isChain_append.mp old
    have joined : ((z::ls)++w.long.support++r).IsChain G.Adj := by
      refine List.IsChain.append ?_ hr ?_
      · apply hl.append w.long.isChain_adj_support
        simpa only [support_head] using joinL
      · simpa only [List.getLast?_append_of_ne_nil _ w.short.support_ne_nil,
          List.getLast?_append_of_ne_nil _ w.long.support_ne_nil,support_last] using joinR
    have last := support_last C
    rw [eq,List.getLast?_append_of_ne_nil _ rn] at last
    obtain ⟨C',sp⟩ := walk_of_chain z z (ls++w.long.support++r) joined
      (by change (((z::ls)++w.long.support)++r).getLast? = _; rwa [List.getLast?_append_of_ne_nil _ rn])
    change C'.support = (z::ls)++w.long.support++r at sp
    have plen := C.length_support
    have qlen := C'.length_support
    rw [eq] at plen
    rw [sp] at qlen
    simp only [List.length_append,List.length_cons,Walk.length_support,w.difference] at plen qlen
    have len : C'.length = C.length+s := by omega
    refine ⟨C',ShortCycleReductions.isCycle_of_nodup_tail C' ?_ (by have := hc.three_le_length; omega),sp,len⟩
    have oldnd := hc.support_nodup
    rw [eq] at oldnd
    change (ls++w.short.support++r).Nodup at oldnd
    rw [sp]
    change (ls++w.long.support++r).Nodup
    obtain ⟨front,rr,split⟩ := List.nodup_append'.mp oldnd
    have ll := (List.nodup_append'.mp front).1
    have avoid {v} (inside : v ∈ w.long.support) (outer : v ∈ (z::ls)++r) : False :=
      off _ outer (mem_union_right _ (List.mem_toFinset.mpr inside))
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_append'.mpr ⟨ll,w.long_path.support_nodup,List.disjoint_left.mpr
      (fun v hl hm ↦ avoid hm (List.mem_append_left _ (List.mem_cons_of_mem z hl)))⟩,rr,?_⟩
    apply List.disjoint_left.mpr
    intro v h k
    rcases List.mem_append.mp h with h | h
    · exact List.disjoint_left.mp split (List.mem_append_left _ h) k
    · exact avoid h (List.mem_append_right _ k)

private theorem separated_blocks {α : Type*} {l p r m q t : List α}
    (eq : l++p++r = m++q++t) (pn : p ≠ []) (qn : q ≠ []) (dis : p.Disjoint q) :
    (∃ g,m = l++p++g ∧ r = g++q++t) ∨ (∃ g,l = m++q++g ∧ t = g++p++r) := by
  have forward {a b c e f g h : List α} (mpos : e = a++h) (rest : b++c = h++(f++g))
      (nonempty : f ≠ []) (sep : b.Disjoint f) : ∃ k,e = a++b++k ∧ c = k++f++g := by
    rcases List.append_eq_append_iff.mp rest with ⟨k,hk,ck⟩ | ⟨k,bk,fg⟩
    · exact ⟨k,by simp [mpos,hk],by simpa [List.append_assoc] using ck⟩
    · cases k with
      | nil => exact ⟨[],by simp [mpos,bk],by simpa using fg.symm⟩
      | cons v vs =>
        have hb : v ∈ b := by simp [bk]
        have head := congrArg List.head? fg
        cases f with
        | nil => contradiction
        | cons w ws =>
          obtain rfl : w = v := by simpa using head
          exact (List.disjoint_left.mp sep hb (by simp)).elim
  rw [List.append_assoc,List.append_assoc] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨h,hm,rest⟩ | ⟨h,hl,rest⟩
  · exact Or.inl (forward hm rest qn dis)
  · exact Or.inr (forward hl rest pn dis.symm)

/-- Replacing one arc preserves the full occurrence and clearance of a
second arc whose alternative vertices are disjoint from the first. -/
theorem occurrence_after_exchange {u v : V} {B s t : ℕ}
    (a : ArcWitness G u B s) (b : ArcWitness G v B t) (l r m n : List V)
    (eq : l++a.short.support++r = m++b.short.support++n)
    (ln : l ≠ []) (rn : r ≠ []) (mn : m ≠ []) (nn : n ≠ [])
    (off : ∀ z ∈ m++n,z ∉ b.routeVertices G)
    (dis : Disjoint (a.routeVertices G) (b.routeVertices G)) :
    ∃ m' n' : List V,l++a.long.support++r = m'++b.short.support++n' ∧
      m' ≠ [] ∧ n' ≠ [] ∧ ∀ z ∈ m'++n',z ∉ b.routeVertices G := by
  have sep : a.short.support.Disjoint b.short.support := List.disjoint_left.mpr fun z ha hb ↦
    Finset.disjoint_left.mp dis (mem_union_left _ (List.mem_toFinset.mpr ha))
      (mem_union_left _ (List.mem_toFinset.mpr hb))
  have safe {z} (h : z ∈ a.long.support) : z ∉ b.routeVertices G :=
    fun hb ↦ Finset.disjoint_left.mp dis (mem_union_right _ (List.mem_toFinset.mpr h)) hb
  rcases separated_blocks eq a.short.support_ne_nil b.short.support_ne_nil sep with
    ⟨g,hm,hr⟩ | ⟨g,hl,hn⟩
  · refine ⟨l++a.long.support++g,n,by simp [hr,List.append_assoc],by simp [ln],nn,?_⟩
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with ((h | h) | h) | h
    · exact off _ (by simp [hm,h])
    · exact safe h
    · exact off _ (by simp [hm,h])
    · exact off _ (by simp [h])
  · refine ⟨m,g++a.long.support++r,by simp [hl,List.append_assoc],mn,by simp [rn],?_⟩
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with h | ((h | h) | h)
    · exact off _ (by simp [h])
    · exact off _ (by simp [hn,h])
    · exact safe h
    · exact off _ (by simp [hn,h])

def CycleOccurrence {x : V} (C : G.Walk x x) (B s : ℕ) (u : V) : Prop :=
  ∃ w : ArcWitness G u B s, ∃ l r : List V,C.support = l++w.short.support++r ∧
    l ≠ [] ∧ r ≠ [] ∧ ∀ z ∈ l++r,z ∉ w.routeVertices G

private theorem strengthen_right {α β : Type*} {R : α → β → Prop} {xs ys}
    (h : List.Forall₂ R xs ys) : List.Forall₂ (fun a b ↦ b ∈ ys ∧ R a b) xs ys := by
  induction h with
  | nil => exact .nil
  | cons head tail ih =>
    exact .cons ⟨by simp,head⟩ (ih.imp fun _ _ h ↦ ⟨List.mem_cons_of_mem _ h.1,h.2⟩)

/-- Realize any multiset of increments covered by the occurrences on one cycle. -/
theorem cycle_of_occurrence_counts {x : V} (C : G.Walk x x) (hc : C.IsCycle) {B : ℕ}
    {ss : List ℕ} {roots : List V} (typed : List.Forall₂ (CycleOccurrence C B) ss roots)
    (sep : roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v))
    (us : List ℕ) (available : ∀ s,us.count s ≤ ss.count s) : HasCycleLength G (C.length+us.sum) := by
  obtain ⟨selected,perm,sub⟩ := List.subperm_iff_count.mpr available
  rw [← perm.sum_eq]
  clear available perm us
  induction ss generalizing C roots selected with
  | nil =>
    obtain rfl := List.sublist_nil.mp sub
    exact ⟨x,C,hc,by simp⟩
  | cons s ss ih =>
    cases typed with
    | @cons _ u _ vs head tail =>
      obtain ⟨far,rest⟩ := List.pairwise_cons.mp sep
      cases sub with
      | cons _ keep => exact ih C hc tail rest _ keep
      | cons₂ _ keep =>
        obtain ⟨a,l,r,eq,ln,rn,off⟩ := head
        obtain ⟨C',simple,changed,len⟩ := replace_cycle_arc C hc a l r ln rn eq off
        have next : List.Forall₂ (CycleOccurrence C' B) ss vs := by
          apply (strengthen_right tail).imp
          rintro t v ⟨hv,b,m,n,old,mn,nn,clear⟩
          have dis := a.disjoint_routes_of_separated G b (far v hv)
          obtain ⟨m',n',new,nl,nr,clean⟩ := occurrence_after_exchange a b l r m n
            (eq.symm.trans old) ln rn mn nn clear dis
          exact ⟨b,m',n',changed.trans new,nl,nr,clean⟩
        have result := ih C' simple next rest _ keep
        simpa only [List.sum_cons,len,Nat.add_assoc] using result

end Erdos64.ExpanderExactCycles



