import Erdos64.ExpanderTrimTimes

namespace Erdos64.ExpanderExactCycles

open Finset SimpleGraph
open scoped Classical

namespace PackedClosingData

variable {n D P B Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData G D P B Q S)

def legs := [d.sample.first,d.sample.second,d.sample.third]
abbrev target := P/2-7*d.L
noncomputable abbrev stop (xs : List (Fin n)) := erasedStop xs d.target (d.N-d.L)
noncomputable abbrev stoppedTrace (xs : List (Fin n)) := xs.take (d.stop xs+1)
noncomputable abbrev route (xs : List (Fin n)) := chronologicalErase (d.stoppedTrace xs)
noncomputable abbrev initialSet := initialNetwork d.sample.initialLeft d.sample.initialRight
noncomputable abbrev exposed := exposedVertices G B d.initialSet
  (d.stoppedTrace d.sample.first) (d.stoppedTrace d.sample.second) (d.stoppedTrace d.sample.third)

/-- Both terminal bridges and the L steps following each of the three stops. -/
noncomputable def terminalSet : Finset (Fin n) := univ.filter fun x ↦
  x ∈ d.sample.terminalLeft ∨ x ∈ d.sample.terminalRight ∨
  ∃ xs ∈ d.legs,∃ e,d.stop xs ≤ e ∧ e ≤ d.stop xs+d.L ∧ xs[e]? = some x

private theorem any_of_mem {V : Type*} {s : ClosingSample V} {xs : List V}
    (h : xs ∈ [s.first,s.second,s.third]) {p : List V → Prop} (hx : p xs) : anyWalk p s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

theorem leg_length {xs} (leg : xs ∈ d.legs) : xs.length = d.N+1 := by
  have h := d.valid
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
  rcases leg with rfl | rfl | rfl
  · exact h.1.1
  · exact h.2.1.1
  · exact h.2.2.1.1

theorem legs_disjoint {xs ys} (hx : xs ∈ d.legs) (hy : ys ∈ d.legs) (neq : xs ≠ ys) :
    List.Disjoint xs ys := by
  have no (u v : List (Fin n)) (len : v.length = d.N+1)
      (safe : ¬hitsAt (range (d.N+1)) (networkNeighborhood G (2*B) u.toFinset) v) : List.Disjoint u v := by
    apply List.disjoint_left.mpr
    intro x xu xv
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp xv
    have jb := (List.getElem?_eq_some_iff.mp hj).1
    have dist := separated_walks_vertices G safe xu hj (by omega)
    simp at dist
  have pairs : ¬anyPair (fun us vs ↦ hitsAt (range (d.N+1)) (networkNeighborhood G (2*B) us.toFinset) vs) d.sample :=
    fun h ↦ d.avoids (Or.inr (Or.inr (Or.inl h)))
  have d12 := no _ _ d.valid.2.1.1 (fun h ↦ pairs (Or.inl h))
  have d13 := no _ _ d.valid.2.2.1.1 (fun h ↦ pairs (Or.inr (Or.inl h)))
  have d23 := no _ _ d.valid.2.2.1.1 (fun h ↦ pairs (Or.inr (Or.inr h)))
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact False.elim (neq rfl) | assumption | exact d12.symm | exact d13.symm | exact d23.symm

theorem terminal_bridges_avoid {x : Fin n} (exp : x ∈ d.exposed) :
    x ∉ d.sample.terminalLeft ∧ x ∉ d.sample.terminalRight := by
  have no : ¬terminalHit G d.target (d.N-d.L) d.L B d.sample :=
    fun h ↦ d.avoids (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hit (p : List (Fin n)) (len : p.length = 2*d.L+1) (mem : x ∈ p) :
      hitsAt (range (2*d.L+1)) d.exposed p := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨j,mem_range.mpr (by omega),x,exp,hj⟩
  exact ⟨fun h ↦ no (Or.inl (hit _ d.valid.2.2.2.2.2.1.1.1 h)),
    fun h ↦ no (Or.inr (hit _ d.valid.2.2.2.2.2.2.1.1 h))⟩

theorem prefix_mem_exposed {x : Fin n} {xs} (leg : xs ∈ d.legs) (mem : x ∈ d.stoppedTrace xs) : x ∈ d.exposed := by
  apply (mem_exposedVertices ..).2
  apply Or.inr
  refine ⟨x,?_,by simp⟩
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
  rcases leg with rfl | rfl | rfl <;> simp [mem]

theorem contact_bounds {xs} (leg : xs ∈ d.legs) {j x} (atx : (d.route xs)[j]? = some x) :
    (x ∈ d.initialSet → j ≤ d.L) ∧ (x ∈ d.terminalSet → d.target-j ≤ d.L) := by
  have ⟨_,time,len,_⟩ := d.packed xs leg
  change d.stop xs ≤ d.N-d.L at time
  have whole := d.room
  have raw : x ∈ d.stoppedTrace xs := (chronologicalErase_sublist _).subset (List.mem_iff_getElem?.2 ⟨j,atx⟩)
  have safe := d.avoids
  constructor
  · apply initial_contact_position G d.initialSet (B := B) (N := d.N) (t := d.stop xs) _ (by omega) len atx
    exact fun h ↦ safe (Or.inr (Or.inr (Or.inr (Or.inl (any_of_mem leg h)))))
  · intro contact
    obtain ⟨avoidL,avoidR⟩ := d.terminal_bridges_avoid (d.prefix_mem_exposed leg raw)
    rcases (mem_filter.mp contact).2 with left | right | ⟨ys,hy,e,afterStop,endTime,he⟩
    · exact False.elim (avoidL left)
    · exact False.elim (avoidR right)
    by_cases same : xs = ys
    · subst ys
      exact extension_contact_position G
        (fun h ↦ safe (Or.inr (Or.inl (any_of_mem leg h)))) afterStop
        (by omega) len atx he
    · exact False.elim (List.disjoint_left.mp (d.legs_disjoint leg hy same)
        ((List.take_sublist ..).subset raw) (List.mem_iff_getElem?.2 ⟨e,he⟩))

theorem networks_disjoint : Disjoint d.initialSet d.terminalSet := by
  apply Finset.disjoint_left.mpr
  intro x initial terminal
  have exp : x ∈ d.exposed := (mem_exposedVertices ..).2 (Or.inl initial)
  have ⟨noL,noR⟩ := d.terminal_bridges_avoid exp
  rcases (mem_filter.mp terminal).2 with left | right | ⟨xs,leg,e,afterStop,finish,atx⟩
  · exact noL left
  · exact noR right
  have ⟨lo,hi,_,_⟩ := d.packed xs leg
  change d.target ≤ d.stop xs at lo
  change d.stop xs ≤ d.N-d.L at hi
  have margin : P/10+2*d.L < d.target := d.margin
  have room := d.room
  have hit : hitsAt (Ioc d.L d.N) (networkNeighborhood G B d.initialSet) xs :=
    ⟨e,mem_Ioc.mpr ⟨by omega,by omega⟩,x,(mem_networkNeighborhood ..).2 ⟨x,initial,by simp⟩,atx⟩
  exact d.avoids (Or.inr (Or.inr (Or.inr (Or.inl (any_of_mem leg hit)))))

end PackedClosingData
end Erdos64.ExpanderExactCycles
