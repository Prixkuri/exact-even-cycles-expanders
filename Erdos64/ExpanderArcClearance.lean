import Erdos64.ExpanderTrimmedArcs

namespace Erdos64.ExpanderExactCycles.PackedClosingData

open SimpleGraph Finset
open scoped Classical

variable {n D P B Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData G D P B Q S)

open private any_of_mem from Erdos64.ExpanderNetworkContacts

theorem distinct_legs_far {xs ys} (hx : xs ∈ d.legs) (hy : ys ∈ d.legs) (neq : xs ≠ ys)
    {u v} (hu : u ∈ xs) (hv : v ∈ ys) : ((2*B : ℕ) : ENat) < G.edist u v := by
  have pairs : ¬anyPair (fun us vs ↦ hitsAt (range (d.N+1)) (networkNeighborhood G (2*B) us.toFinset) vs) d.sample :=
    fun h ↦ d.avoids (Or.inr (Or.inr (Or.inl h)))
  have far {as bs : List (Fin n)} (length : bs.length = d.N+1)
      (safe : ¬hitsAt (range (d.N+1)) (networkNeighborhood G (2*B) as.toFinset) bs)
      {p q} (hp : p ∈ as) (hq : q ∈ bs) : ((2*B : ℕ) : ENat) < G.edist p q := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hq
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact separated_walks_vertices G safe hp hi (by omega)
  have f12 := @far d.sample.first d.sample.second d.valid.2.1.1 (fun h ↦ pairs (Or.inl h))
  have f13 := @far d.sample.first d.sample.third d.valid.2.2.1.1 (fun h ↦ pairs (Or.inr (Or.inl h)))
  have f23 := @far d.sample.second d.sample.third d.valid.2.2.1.1 (fun h ↦ pairs (Or.inr (Or.inr h)))
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact False.elim (neq rfl) | exact f12 hu hv | exact f13 hu hv |
      exact f23 hu hv | rw [G.edist_comm]; first | exact f12 hv hu | exact f13 hv hu | exact f23 hv hu

theorem arc_avoids_networks {xs} (leg : xs ∈ d.legs) {j s} (early : j ∈ earlyStarts (P/10) d.L B d.k)
    {u} (w : ArcWitness G u B s) (start : xs[j+d.k]? = some u) :
    Disjoint (w.routeVertices G) d.initialSet ∧ Disjoint (w.routeVertices G) d.terminalSet ∧
    ∀ ys ∈ d.legs, xs ≠ ys → Disjoint (w.routeVertices G) ys.toFinset := by
  have ⟨lo,hi⟩ := d.early j early
  have ⟨lower,upper,_,_⟩ := d.packed xs leg
  change d.target ≤ d.stop xs at lower
  change d.stop xs ≤ d.N-d.L at upper
  have margin : P/10+2*d.L < d.target := d.margin
  have room := d.room
  have rootMem := List.mem_iff_getElem?.2 ⟨_,start⟩
  have other {ys} (hy : ys ∈ d.legs) (hne : xs ≠ ys) {x} (mem : x ∈ w.routeVertices G)
      (iny : x ∈ ys) : False := (d.distinct_legs_far leg hy hne rootMem iny).not_ge
        ((w.edist_le_of_mem_routes G mem).trans (by exact_mod_cast (show B ≤ 2*B by omega)))
  refine ⟨early_routes_avoid_initial G _ w (fun h ↦ d.avoids (Or.inr (Or.inr (Or.inr
    (Or.inl (any_of_mem leg h)))))) (by omega) (by omega) start,?_,fun ys hy hne ↦
      Finset.disjoint_left.mpr (fun _ hx hm ↦ other hy hne hx (List.mem_toFinset.mp hm))⟩
  apply Finset.disjoint_left.mpr
  intro x mem term
  have raw : u ∈ d.stoppedTrace xs := List.mem_iff_getElem?.2
    ⟨_,(List.getElem?_take_of_lt (by omega : j+d.k < d.stop xs+1)).trans start⟩
  have exp : x ∈ d.exposed := by
    apply (mem_exposedVertices ..).2
    refine Or.inr ⟨u,?_,w.edist_le_of_mem_routes G mem⟩
    simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
    rcases leg with rfl | rfl | rfl <;> simp [raw]
  obtain ⟨hl,hr⟩ := d.terminal_bridges_avoid exp
  rcases (mem_filter.mp term).2 with left | right | ⟨ys,hy,e,hlo,hhi,he⟩
  · exact hl left
  · exact hr right
  by_cases same : xs = ys
  · subst ys
    exact early_routes_avoid_extension G w (fun h ↦ d.avoids (Or.inr (Or.inl (any_of_mem leg h))))
      (by omega) (by omega) start he mem
  · exact other hy same mem (List.mem_iff_getElem?.2 ⟨_,he⟩)

end Erdos64.ExpanderExactCycles.PackedClosingData

