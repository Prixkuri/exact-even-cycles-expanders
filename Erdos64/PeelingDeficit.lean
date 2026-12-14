import Erdos64.FixedGirthShortCycle

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph HighEvenGirth
open scoped Classical

private theorem edge_count {A : Type*} [Fintype A] (J : SimpleGraph A) [DecidableRel J.Adj] :
    Nat.card J.edgeSet = J.edgeFinset.card := by
  rw [Nat.card_eq_fintype_card]; exact (Set.toFinset_card _).symm

/-- Positive excess outside a peeled core and lost degree inside it
share a single budget: the original total degree deficit below two. -/
theorem peeling_deficit_budget {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (C : PeeledCore F) [Fintype C.Vertex] :
    let S := (Finset.univ : Finset C.Vertex).map C.inclusion.toEmbedding
    (∑ v ∈ Sᶜ, (F.degree v-2)) +
      (∑ v : C.Vertex, (F.degree (C.inclusion v) - C.graph.degree v)) ≤
      ∑ v, (2-F.degree v) := by
  classical
  intro S
  have minC (v : C.Vertex) : 2 ≤ C.graph.degree v := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using C.minDegree v
  have monotone (v : C.Vertex) : C.graph.degree v ≤ F.degree (C.inclusion v) := by
    simpa only [card_neighborSet_eq_degree] using
      Fintype.card_le_of_injective _ (C.inclusion.mapNeighborSet v).injective
  have excess := C.excess
  rw [edge_count F,edge_count C.graph,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at excess
  have signed (v : V) : (F.degree v-2)+2 = F.degree v + (2-F.degree v) := by omega
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => signed v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    F.sum_degrees_eq_twice_card_edges] at total
  have inside (v : C.Vertex) : (F.degree (C.inclusion v)-2)+2 =
      (F.degree (C.inclusion v)-C.graph.degree v) + C.graph.degree v := by
    have := minC v
    have := monotone v
    omega
  have sumIn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => inside v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    C.graph.sum_degrees_eq_twice_card_edges] at sumIn
  have partition := Finset.sum_add_sum_compl S (fun v => F.degree v-2)
  dsimp only [S] at partition
  rw [Finset.sum_map] at partition
  change (∑ v : C.Vertex, (F.degree (C.inclusion v)-2)) + (∑ v ∈ Sᶜ, (F.degree v-2)) = _ at partition
  omega

/-- A core vertex adjacent to an omitted vertex has permanently lost at
least one neighbor. This costs one unit of the same deficit budget. -/
private theorem degree_loss_at_boundary {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (C : PeeledCore F) [Fintype C.Vertex] {v : C.Vertex} {x : V}
    (adj : F.Adj (C.inclusion v) x) (outside : x ∉ (Finset.univ : Finset C.Vertex).map C.inclusion.toEmbedding) :
    C.graph.degree v < F.degree (C.inclusion v) := by
  classical
  let mapped := (C.graph.neighborFinset v).map C.inclusion.toEmbedding
  have sub : mapped ⊆ F.neighborFinset (C.inclusion v) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hy
    exact (F.mem_neighborFinset ..).mpr (C.inclusion.map_rel_iff.mpr ((C.graph.mem_neighborFinset ..).mp ha))
  have off : x ∉ mapped := fun hx => by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact outside (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have lt := Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr ⟨x,(F.mem_neighborFinset ..).mpr adj,off⟩)
  simpa [mapped,card_neighborFinset_eq_degree] using lt

/-- The number of omitted vertices of degree at least three, plus the
number of surviving vertices that lost a neighbor, is bounded by the
initial degree deficit. -/
theorem peeling_exception_count {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (C : PeeledCore F) [Fintype C.Vertex] :
    let S := (Finset.univ : Finset C.Vertex).map C.inclusion.toEmbedding
    (Sᶜ.filter fun v => 3 ≤ F.degree v).card +
      (Finset.univ.filter fun v => C.graph.degree v < F.degree (C.inclusion v)).card ≤
      ∑ v, (2-F.degree v) := by
  classical
  intro S
  have budget := peeling_deficit_budget F C
  have out := Finset.sum_le_sum (s := Sᶜ) (fun v _ =>
    show (if 3 ≤ F.degree v then 1 else 0) ≤ F.degree v - 2 by split <;> omega)
  have core := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show (if C.graph.degree v < F.degree (C.inclusion v) then 1 else 0) ≤
      F.degree (C.inclusion v)-C.graph.degree v by split <;> omega)
  simp only [Finset.sum_boole,Nat.cast_id] at out core
  exact (Nat.add_le_add out core).trans budget

/-- If every vertex has at most one marked neighbor, each omitted mark can
be charged to a distinct unmarked neighbor. Such a neighbor is initially
low, initially unmarked of degree two, or charged by the peeling budget. -/
theorem omitted_degree_two_marks {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (C : PeeledCore F) [Fintype C.Vertex] (M : Finset V) (two : ∀ x ∈ M, F.degree x = 2)
    (unique : ∀ z, ∀ x ∈ M, ∀ y ∈ M, F.Adj z x → F.Adj z y → x = y) :
    let S := (Finset.univ : Finset C.Vertex).map C.inclusion.toEmbedding
    (M \ S).card ≤ (Finset.univ.filter fun v => F.degree v ≤ 1).card +
      ((Finset.univ.filter fun v => F.degree v = 2) \ M).card + ∑ v, (2-F.degree v) := by
  classical
  intro S
  let L := Finset.univ.filter fun v => F.degree v ≤ 1
  let B := (Finset.univ.filter fun v => F.degree v = 2) \ M
  let H := Sᶜ.filter fun v => 3 ≤ F.degree v
  let T := Finset.univ.filter fun v => C.graph.degree v < F.degree (C.inclusion v)
  let D := T.map C.inclusion.toEmbedding
  have pick (x : ↥(M \ S)) : ∃ v, F.Adj x.val v ∧ v ∉ M := by
    by_contra! all
    have small : (F.neighborFinset x.val).card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
      have adjA := (F.mem_neighborFinset ..).mp ha
      have adjB := (F.mem_neighborFinset ..).mp hb
      exact unique _ _ (all _ adjA) _ (all _ adjB) adjA adjB)
    rw [card_neighborFinset_eq_degree,two _ (Finset.mem_sdiff.mp x.property).1] at small
    omega
  choose f adj outside using pick
  have image (x : ↥(M \ S)) : f x ∈ (L ∪ B) ∪ (H ∪ D) := by
    by_cases mem : f x ∈ S
    · obtain ⟨v,_,eq⟩ := Finset.mem_map.mp mem
      change C.inclusion v = f x at eq
      have edge : F.Adj (C.inclusion v) x.val := eq ▸ (adj x).symm
      have loss := degree_loss_at_boundary F C edge (Finset.mem_sdiff.mp x.property).2
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨v,Finset.mem_filter.mpr ⟨by simp,loss⟩,eq⟩))
    by_cases high : 3 ≤ F.degree (f x)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr mem,high⟩))
    by_cases low : F.degree (f x) ≤ 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp,low⟩))
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨by simp,by omega⟩,outside x⟩))
  let charge (x : ↥(M \ S)) : ↥((L ∪ B) ∪ (H ∪ D)) := ⟨f x,image x⟩
  have inj : Function.Injective charge := by
    intro x y eq
    have same : f x = f y := congrArg Subtype.val eq
    exact Subtype.ext (unique _ _ (Finset.mem_sdiff.mp x.property).1 _
      (Finset.mem_sdiff.mp y.property).1 (adj x).symm (same ▸ (adj y).symm))
  have size := Finset.card_le_card_of_injective inj
  have budget : H.card + T.card ≤ _ := peeling_exception_count F C
  have limits := (Finset.card_union_le (L ∪ B) (H ∪ D)).trans
    (Nat.add_le_add (Finset.card_union_le L B) (Finset.card_union_le H D))
  have eq : D.card = T.card := Finset.card_map _
  exact size.trans (limits.trans (by change _ ≤ L.card+B.card+_; omega))

end Erdos64.FixedOrdinaryGirth
