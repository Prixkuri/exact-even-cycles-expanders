import Erdos64.IncidencePathPacking

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def closedNeighbors (S : Finset V) : Finset V := S ∪ S.biUnion (fun x => G.neighborFinset x)

theorem mem_closedNeighbors (S : Finset V) (v : V) :
    v ∈ closedNeighbors G S ↔ v ∈ S ∨ ∃ a ∈ S, G.Adj a v := by simp [closedNeighbors]

theorem closedNeighbors_mono {S A : Finset V} (sub : S ⊆ A) :
    closedNeighbors G S ⊆ closedNeighbors G A := by
  intro v h
  rw [mem_closedNeighbors] at h ⊢
  exact h.elim (fun hs => Or.inl (sub hs)) (fun ⟨a,ha,edge⟩ => Or.inr ⟨a,sub ha,edge⟩)

noncomputable def incidenceMarks (S A : Finset V) : Finset ↥((↑A : Set V)ᶜ) :=
  Finset.univ.filter fun v => (G.induce (↑A : Set V)ᶜ).degree v = 2 ∧ ∃ a ∈ S, G.Adj a v.val

/-- Every unmarked degree-two vertex outside A lies in the new part
of the closed neighborhood. -/
theorem unmarked_le_neighborhood_growth (S A : Finset V) (sub : S ⊆ A) (minG : ∀ v, 3 ≤ G.degree v) :
    ((Finset.univ.filter fun v => (G.induce (↑A : Set V)ᶜ).degree v = 2) \ incidenceMarks G S A).card ≤
      (closedNeighbors G A \ closedNeighbors G S).card := by
  classical
  apply Finset.card_le_card_of_injOn Subtype.val _ (Subtype.val_injective.injOn)
  intro v hv
  obtain ⟨h,miss⟩ := Finset.mem_sdiff.mp hv
  have deg := (Finset.mem_filter.mp h).2
  have noS : ¬ ∃ a ∈ S, G.Adj a v.val := fun h => miss (Finset.mem_filter.mpr ⟨by simp,deg,h⟩)
  have hasA : ∃ a ∈ A, G.Adj a v.val := by
    by_contra! no
    have all : G.neighborSet v.val ⊆ (↑A : Set V)ᶜ := by
      intro a adj ha
      exact no a ha (G.adj_symm adj)
    have eq := G.degree_induce_of_neighborSet_subset (v := v) all
    have := minG v.val
    omega
  exact Finset.mem_sdiff.mpr ⟨(mem_closedNeighbors ..).mpr (Or.inr hasA),
    fun h => ((mem_closedNeighbors ..).mp h).elim (fun hs => v.property (sub hs)) noS⟩

/-- Charge the high ends of edges incident with X to their cubic
neighbors. Each cubic vertex can receive at most three charges. -/
theorem incidence_sum_of_marks (X S A : Finset V) (xs : X ⊆ S) (sa : S ⊆ A)
    (cubicEnd : ∀ x y, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3) :
    (∑ x ∈ X, G.degree x) ≤ 6*A.card +
      3*(Finset.univ.filter fun v => (G.induce (↑A : Set V)ᶜ).degree v ≤ 1).card +
      3*(incidenceMarks G S A).card := by
  classical
  let F := G.induce (↑A : Set V)ᶜ
  let U := Finset.univ.filter fun v => F.degree v ≤ 1
  let M := incidenceMarks G S A
  let H := X.filter fun x => G.degree x ≠ 3
  let Z := H.biUnion (fun x => G.neighborFinset x)
  have cub (v) (hv : v ∈ Z) : G.degree v = 3 := by
    obtain ⟨x,hx,adj⟩ := Finset.mem_biUnion.mp hv
    exact (cubicEnd _ _ ((G.mem_neighborFinset ..).mp adj)).resolve_left (Finset.mem_filter.mp hx).2
  have mark (v) (hv : v ∈ Z) (off : v ∉ A) : (⟨v,off⟩ : ↥((↑A : Set V)ᶜ)) ∈ U ∪ M := by
    let w : ↥((↑A : Set V)ᶜ) := ⟨v,off⟩
    obtain ⟨x,hx,adj⟩ := Finset.mem_biUnion.mp hv
    have hxS := xs (Finset.mem_filter.mp hx).1
    have edge := (G.mem_neighborFinset ..).mp adj
    let emb := Function.Embedding.subtype (· ∈ (↑A : Set V)ᶜ)
    let N := (F.neighborFinset w).map emb
    have subN : N ⊆ G.neighborFinset v := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
      exact (G.mem_neighborFinset ..).mpr ((F.mem_neighborFinset ..).mp hy)
    have miss : x ∉ N := by
      intro h
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp h
      exact y.property (sa hxS)
    have bound := Finset.card_lt_card ((Finset.ssubset_iff_of_subset subN).mpr
      ⟨x,(G.mem_neighborFinset ..).mpr edge.symm,miss⟩)
    simp only [N,Finset.card_map,card_neighborFinset_eq_degree,cub v hv] at bound
    by_cases low : F.degree w ≤ 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp,low⟩)
    · have eq : F.degree w = 2 := by omega
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp,eq,⟨x,hxS,edge⟩⟩)
  let emb := Function.Embedding.subtype (· ∈ (↑A : Set V)ᶜ)
  have subset : Z ⊆ A ∪ (U ∪ M).map emb := by
    intro v hv
    by_cases ha : v ∈ A
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v,ha⟩,mark v hv ha,rfl⟩)
  have size := (Finset.card_le_card subset).trans (Finset.card_union_le ..)
  rw [Finset.card_map] at size
  have um := Finset.card_union_le U M
  have row (x) (hx : x ∈ H) : G.degree x = ∑ v ∈ Z, (if G.Adj x v then 1 else 0) := by
    have eq : Z.filter (G.Adj x) = G.neighborFinset x := by
      ext v
      simp only [Finset.mem_filter,mem_neighborFinset]
      exact ⟨And.right,fun h => ⟨Finset.mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset ..).mpr h⟩,h⟩⟩
    simp [Finset.sum_boole,eq]
  have col (v) (hv : v ∈ Z) : (∑ x ∈ H, if G.Adj x v then 1 else 0) ≤ 3 := by
    have sub : H.filter (fun x => G.Adj x v) ⊆ G.neighborFinset v :=
      fun x hx => (G.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hx).2.symm
    simpa only [Finset.sum_boole,Nat.cast_id,card_neighborFinset_eq_degree,cub v hv] using Finset.card_le_card sub
  have high : (∑ x ∈ H, G.degree x) ≤ Z.card*3 := by
    rw [Finset.sum_congr rfl row,Finset.sum_comm]
    simpa using (Finset.sum_le_sum col)
  have split := Finset.sum_filter_add_sum_filter_not X (fun x => G.degree x ≠ 3) (fun x => G.degree x)
  have low : (∑ x ∈ X.filter (fun x => ¬ G.degree x ≠ 3), G.degree x) ≤ A.card*3 := by
    have h := Finset.sum_le_sum (s := X.filter (fun x => ¬ G.degree x ≠ 3)) (fun x hx =>
      (not_not.mp (Finset.mem_filter.mp hx).2).le)
    simp only [Finset.sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card ((Finset.filter_subset ..).trans (xs.trans sa))))
  change (∑ x ∈ H, _) + _ = _ at split
  change _ ≤ 6*A.card+3*U.card+3*M.card
  omega

/-- A vertex that falls to degree zero or one has two distinct neighbors
in A. Its singleton interior is therefore hit by any maximal two-edge packing. -/
theorem low_vertices_le_two_edge_packing (A : Finset V) (P : RoutePacking G A 2)
    (minG : ∀ v, 3 ≤ G.degree v) :
    (Finset.univ.filter fun v => (G.induce (↑A : Set V)ᶜ).degree v ≤ 1).card ≤ P.family.card := by
  classical
  apply le_trans _ (by simpa using RoutePacking.union_bound G P :
    (P.family.biUnion id).card ≤ P.family.card)
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro v hv
  have low := (Finset.mem_filter.mp hv).2
  have mapped := congrArg Finset.card (G.map_neighborFinset_induce v)
  simp only [Finset.card_map,card_neighborFinset_eq_degree] at mapped
  have part := Finset.card_sdiff_add_card_inter (G.neighborFinset v.val) A
  have eq : G.neighborFinset v.val ∩ ((↑A : Set V)ᶜ).toFinset = G.neighborFinset v.val \ A := by ext; simp
  rw [eq] at mapped
  rw [card_neighborFinset_eq_degree] at part
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < (G.neighborFinset v.val ∩ A).card by
    have := minG v.val; omega)
  obtain ⟨av,aA⟩ := Finset.mem_inter.mp ha
  obtain ⟨bv,bA⟩ := Finset.mem_inter.mp hb
  have route : RouteInterior G A 2 {v.val} := ⟨a,aA,b,bA,ne,v.val,v.val,Walk.nil,
    ((G.mem_neighborFinset ..).mp av).symm,((G.mem_neighborFinset ..).mp bv).symm,
    by simp,by simp,by simp,Finset.disjoint_singleton_left.mpr v.property⟩
  obtain ⟨z,hz,hit⟩ := P.hits _ route
  simpa only [Finset.mem_singleton.mp hz] using hit

end Erdos64.FixedOrdinaryGirth
