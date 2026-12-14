import Erdos64.ExpanderTrimmedPaths

namespace Erdos64.ExpanderExactCycles.PackedClosingData

open SimpleGraph Finset
open scoped Classical

variable {n D P B Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData G D P B Q S)

open private any_of_mem from Erdos64.ExpanderNetworkContacts

theorem repeated_vertex_gap {xs} (leg : xs ∈ d.legs) {i j : ℕ} {v : Fin n}
    (hi : xs[i]? = some v) (hj : xs[j]? = some v) : j ≤ i+d.L := by
  by_contra! far
  have jlt := (List.getElem?_eq_some_iff.mp hj).1
  have len := d.leg_length leg
  have sep := far_times_separated G (fun bad ↦ d.avoids (Or.inr (Or.inl (any_of_mem leg bad))))
    far (show j ≤ d.N by omega) hi hj
  simp at sep

theorem raw_contact_times {xs} (leg : xs ∈ d.legs) {i x} (inside : i ≤ d.stop xs)
    (hit : xs[i]? = some x) :
    (x ∈ d.initialSet → i ≤ d.L) ∧ (x ∈ d.terminalSet → d.stop xs ≤ i+d.L) := by
  have len := d.leg_length leg
  have ilt := (List.getElem?_eq_some_iff.mp hit).1
  constructor
  · intro hx
    by_contra! late
    have bad : hitsAt (Ioc d.L d.N) (networkNeighborhood G B d.initialSet) xs :=
      ⟨i,mem_Ioc.mpr ⟨late,by omega⟩,x,(mem_networkNeighborhood ..).2 ⟨x,hx,by simp⟩,hit⟩
    exact d.avoids (Or.inr (Or.inr (Or.inr (Or.inl (any_of_mem leg bad)))))
  · intro hx
    have raw : x ∈ d.stoppedTrace xs := List.mem_iff_getElem?.2
      ⟨i,(List.getElem?_take_of_lt (by omega : i < d.stop xs+1)).trans hit⟩
    have ⟨hl,hr⟩ := d.terminal_bridges_avoid (d.prefix_mem_exposed leg raw)
    rcases (mem_filter.mp hx).2 with left | right | ⟨ys,hy,e,hlo,_,he⟩
    · contradiction
    · contradiction
    by_cases same : xs = ys
    · subst ys; exact hlo.trans (d.repeated_vertex_gap leg hit he)
    · exact False.elim (List.disjoint_left.mp (d.legs_disjoint leg hy same)
        (List.mem_iff_getElem?.2 ⟨i,hit⟩) (List.mem_iff_getElem?.2 ⟨e,he⟩))

private theorem middle_index {V : Type*} (l p r : List V) {j : ℕ} (hj : j < p.length) :
    (l ++ p ++ r)[l.length+j]? = p[j]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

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

end Erdos64.ExpanderExactCycles.PackedClosingData
