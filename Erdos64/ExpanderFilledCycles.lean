import Erdos64.ExpanderHeatTails
import Mathlib.Combinatorics.SimpleGraph.Ends.Defs

namespace Erdos64.ExpanderExactCycles

open Finset SimpleGraph
open scoped Classical

/-- For a finite region with more vertices than the permitted cut size,
the vertices of the region adjacent to its exterior exceed that cut size. -/
theorem NoFiniteShore.lt_card_inner_boundary {V : Type*} {G : SimpleGraph V} {b : ℕ}
    (cuts : NoFiniteShore G b) (F : Finset V) (large : b < F.card) :
    b < (F.filter fun x ↦ ∃ y ∉ F, G.Adj x y).card := by
  classical
  let S := F.filter fun x ↦ ∃ y ∉ F, G.Adj x y
  change b < S.card
  by_contra! small
  have size := card_sdiff_add_card_eq_card (filter_subset (fun x ↦ ∃ y ∉ F, G.Adj x y) F)
  change (F \ S).card + S.card = F.card at size
  obtain ⟨x,hx,y,hy,hs,edge⟩ := cuts S (F \ S) small (Finset.disjoint_left.mpr (fun _ hS hF ↦ (mem_sdiff.mp hF).2 hS))
    (card_pos.mp (by omega))
  have outside : y ∉ F := fun h ↦ hy (mem_sdiff.mpr ⟨h,hs⟩)
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,y,outside,edge⟩)

variable {V : Type*} (G : SimpleGraph V)

/-- Outside the fill, a vertex belongs to an infinite connected set avoiding
the deleted vertices. The witness may be the entire complementary component. -/
def vertexFill (K : Set V) : Set V :=
  {v | ¬ ∃ U : Set V, v ∈ U ∧ Disjoint U K ∧ U.Infinite ∧ (G.induce U).Connected}

theorem subset_vertexFill (K : Set V) : K ⊆ vertexFill G K := by
  rintro v hv ⟨U,hu,dis,-,-⟩
  exact Set.disjoint_left.mp dis hu hv

theorem vertexFill_subset_of_subset_fill {K L : Set V}
    (sub : L ⊆ vertexFill G K) : vertexFill G L ⊆ vertexFill G K := by
  rintro v h ⟨U,hu,dis,inf,conn⟩
  apply h
  refine ⟨U,hu,Set.disjoint_left.mpr ?_,inf,conn⟩
  intro x hx hL
  exact sub hL ⟨U,hx,dis,inf,conn⟩

private theorem componentCompl_connected {K : Set V} (C : G.ComponentCompl K) :
    (G.induce (C : Set V)).Connected := by
  let f : C.toSimpleGraph →g G.induce (C : Set V) :=
    { toFun := fun a ↦ ⟨a.val.val,a.val.property,a.property⟩
      map_rel' := fun h ↦ h }
  have onto : Function.Surjective f := by
    rintro ⟨a,ha⟩
    obtain ⟨out,eq⟩ := ha
    exact ⟨⟨⟨a,out⟩,eq⟩,rfl⟩
  exact C.connected_toSimpleGraph.map f onto

/-- Off the deleted set, membership in the fill is precisely finiteness
of the vertex's component of the complement. -/
theorem mem_vertexFill_iff_component_finite {K : Set V} {v : V} (out : v ∉ K) :
    v ∈ vertexFill G K ↔ (G.componentComplMk out : Set V).Finite := by
  let C := G.componentComplMk out
  have mem : v ∈ C := G.componentComplMk_mem out
  constructor
  · intro h
    by_contra inf
    exact h ⟨C,mem,C.disjoint_right.symm,inf,componentCompl_connected G C⟩
  · rintro finite ⟨U,hv,dis,inf,conn⟩
    have sub : U ⊆ Kᶜ := Set.disjoint_left.mp dis
    apply inf
    apply finite.subset
    intro w hw
    refine ⟨sub hw,ConnectedComponent.eq.mpr ?_⟩
    exact (conn.preconnected (⟨w,hw⟩ : U) ⟨v,hv⟩).map (induceHom Hom.id sub)

theorem vertexFill_finite [LocallyFinite G] (conn : G.Connected) (K : Finset V) :
    (vertexFill G K).Finite := by
  classical
  letI : Fact G.Preconnected := ⟨conn.preconnected⟩
  let J := {C : G.ComponentCompl (K : Set V) // (C : Set V).Finite}
  have allFin := Set.finite_iUnion (fun c : J ↦ c.property)
  apply (K.finite_toSet.union allFin).subset
  intro v hv
  by_cases inside : v ∈ K
  · exact Or.inl inside
  · let C := G.componentComplMk (K := (K : Set V)) inside
    have mem : v ∈ C := G.componentComplMk_mem inside
    have finite := (mem_vertexFill_iff_component_finite G inside).mp hv
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨C,finite⟩,mem⟩)

/-- A vertex adjacent to the unfilled exterior can itself stay in the
fill only when it belongs to the original deleted set. -/
theorem mem_of_adj_outside_fill {K : Set V} {x y : V} (hx : x ∈ vertexFill G K)
    (hy : y ∉ vertexFill G K) (edge : G.Adj x y) : x ∈ K := by
  classical
  by_contra out
  obtain ⟨U,mem,dis,inf,conn⟩ := Classical.not_not.mp hy
  have single : (G.induce ({x} : Set V)).Connected := by
    simpa using (Walk.nil : G.Walk x x).connected_induce_support
  exact hx ⟨{x} ∪ U, Or.inl rfl, Set.disjoint_union_left.mpr
    ⟨Set.disjoint_left.mpr (by simpa using out),dis⟩,
    inf.mono Set.subset_union_right,
    induce_connected_adj_union single conn (Set.mem_singleton x) mem edge⟩

/-- Minimize over actual simple cycles. Any cycle in the minimizing fill
must pass through every vertex of that fill adjacent to its exterior. -/
theorem exists_min_fill_cycle [LocallyFinite G] (conn : G.Connected)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      ∀ v (q : G.Walk v v), q.IsCycle →
        {z | z ∈ q.support} ⊆ vertexFill G {z | z ∈ c.support} →
        ∀ x ∈ vertexFill G {z | z ∈ c.support}, ∀ y ∉ vertexFill G {z | z ∈ c.support},
          G.Adj x y → x ∈ q.support := by
  classical
  have finite (v) (p : G.Walk v v) : (vertexFill G {z | z ∈ p.support}).Finite := by
    simpa using vertexFill_finite G conn p.support.toFinset
  let P (n : ℕ) := ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
    (vertexFill G {z | z ∈ c.support}).ncard = n
  obtain ⟨u,c,hc⟩ := cyc
  have ex : ∃ n, P n := ⟨_,u,c,hc,rfl⟩
  obtain ⟨v,p,hp,size⟩ := Nat.find_spec ex
  refine ⟨v,p,hp,fun w q hq inside x hx y hy edge ↦ ?_⟩
  have sub := vertexFill_subset_of_subset_fill G inside
  have eq : vertexFill G {z | z ∈ q.support} = vertexFill G {z | z ∈ p.support} := by
    apply Set.eq_of_subset_of_ncard_le sub _ (finite v p)
    rw [size]
    exact Nat.find_min' ex ⟨w,q,hq,rfl⟩
  exact mem_of_adj_outside_fill G (eq.symm ▸ hx) (eq.symm ▸ hy) edge

/-- In the absence of a finite two-cut shore, the minimizing cycle has
at least three exterior contacts. Every simple cycle inside the fill
contains all of these contacts. -/
theorem exists_cycle_forced_contacts [LocallyFinite G] (conn : G.Connected)
    (cuts : NoFiniteShore G 2) (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ ∃ T : Finset V, 3 ≤ T.card ∧
      (∀ x ∈ T, ∃ y ∉ vertexFill G {z | z ∈ c.support}, G.Adj x y) ∧
      ∀ v (q : G.Walk v v), q.IsCycle →
        {z | z ∈ q.support} ⊆ vertexFill G {z | z ∈ c.support} →
        ∀ x ∈ T, x ∈ q.support := by
  classical
  obtain ⟨u,c,hc,forced⟩ := exists_min_fill_cycle G conn cyc
  have fin : (vertexFill G {z | z ∈ c.support}).Finite := by
    simpa using vertexFill_finite G conn c.support.toFinset
  let F := fin.toFinset
  have mem (z) : z ∈ F ↔ z ∈ vertexFill G {a | a ∈ c.support} := fin.mem_toFinset
  have tail : c.support.tail.toFinset ⊆ F := by
    intro z hz
    exact (mem z).mpr (subset_vertexFill G _ (List.mem_of_mem_tail (List.mem_toFinset.mp hz)))
  have bound := Finset.card_le_card tail
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,c.length_support] at bound
  have large := hc.three_le_length
  refine ⟨u,c,hc,F.filter (fun x ↦ ∃ y ∉ F, G.Adj x y),
    cuts.lt_card_inner_boundary F (by omega),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := (mem_filter.mp hx).2
    exact ⟨y,fun h ↦ hy ((mem y).mpr h),e⟩
  · intro v q hq sub x hx
    obtain ⟨inF,y,out,e⟩ := mem_filter.mp hx
    exact forced v q hq sub x ((mem x).mp inF) y (fun h ↦ out ((mem y).mpr h)) e

/-- A finite complementary component must attach at more vertices of
the deleted set than a permitted shore cut. -/
theorem NoFiniteShore.lt_card_component_contacts {b : ℕ} (cuts : NoFiniteShore G b)
    (K : Finset V) (C : G.ComponentCompl (K : Set V)) (fin : (C : Set V).Finite) :
    b < (K.filter fun x ↦ ∃ y ∈ C, G.Adj x y).card := by
  classical
  let T := K.filter fun x ↦ ∃ y ∈ C, G.Adj x y
  change b < T.card
  by_contra! small
  have dis : Disjoint T fin.toFinset := by
    apply Finset.disjoint_left.mpr
    intro z ht hz
    exact ComponentCompl.notMem_of_mem (fin.mem_toFinset.mp hz) (mem_filter.mp ht).1
  obtain ⟨z,hz⟩ := C.nonempty
  obtain ⟨a,ha,v,hv,ht,e⟩ := cuts T fin.toFinset small dis ⟨z,fin.mem_toFinset.mpr hz⟩
  have ac := fin.mem_toFinset.mp ha
  by_cases h : v ∈ K
  · exact ht (mem_filter.mpr ⟨h,a,ac,e.symm⟩)
  · exact hv (fin.mem_toFinset.mpr (ComponentCompl.mem_of_adj a v ac h e))

private theorem cycle_off_base {w : V} (c : G.Walk w w) (hc : c.IsCycle) :
    ∃ H : G.Subgraph, H.Connected ∧ H ≤ c.toSubgraph ∧
      ∀ z, z ∈ H.verts ↔ z ∈ c.support ∧ z ≠ w := by
  cases c with
  | nil => exact (hc.not_nil Walk.Nil.nil).elim
  | cons e p =>
    have n := hc.three_le_length
    simp only [Walk.length_cons] at n
    have last := p.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))
    let m := p.dropLast
    have split : m.concat last = p := p.concat_dropLast last
    have path : p.IsPath := Walk.IsPath.mk' hc.support_nodup
    have off := ((Walk.concat_isPath_iff last).mp (split.symm ▸ path)).2
    refine ⟨m.toSubgraph,m.toSubgraph_connected,?_,?_⟩
    · apply le_trans _ le_sup_right
      rw [← congrArg Walk.toSubgraph split,Walk.concat_eq_append,Walk.toSubgraph_append]
      exact le_sup_left
    · intro z
      rw [Walk.mem_verts_toSubgraph,Walk.support_cons,← congrArg Walk.support split,Walk.support_concat]
      simp only [List.mem_cons,List.concat_eq_append,List.mem_append]
      grind

/-- The original cycle edges contain a connected subgraph on exactly the
remaining cycle vertices after deleting any specified cycle vertex. -/
theorem cycle_connected_off_vertex {u w : V} (c : G.Walk u u) (hc : c.IsCycle)
    (hw : w ∈ c.support) : ∃ H : G.Subgraph, H.Connected ∧ H ≤ c.toSubgraph ∧
      ∀ z, z ∈ H.verts ↔ z ∈ c.support ∧ z ≠ w := by
  classical
  obtain ⟨H,conn,sub,verts⟩ := cycle_off_base G (c.rotate hw) (hc.rotate hw)
  rw [Walk.toSubgraph_rotate] at sub
  refine ⟨H,conn,sub,fun z ↦ ?_⟩
  rw [verts,← Walk.mem_verts_toSubgraph,Walk.toSubgraph_rotate,Walk.mem_verts_toSubgraph]

private theorem acyclic_off_forced_vertex {F : Set V} {w : V}
    (forced : ∀ v (p : G.Walk v v), p.IsCycle → {z | z ∈ p.support} ⊆ F → w ∈ p.support) :
    (G.induce (F \ {w})).IsAcyclic := by
  classical
  let i := SimpleGraph.Embedding.induce (G := G) (F \ {w})
  intro v p hp
  have inside (z : V) (hz : z ∈ (p.map i.toHom).support) : z ∈ F ∧ z ≠ w := by
    rw [Walk.support_map] at hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact a.property
  have hit := forced v.val (p.map i.toHom) (hp.map i.injective)
    (fun z hz ↦ (inside z hz).1)
  exact (inside w hit).2 rfl

private theorem adj_of_connected_in_forest {F : Set V} (forest : (G.induce F).IsAcyclic)
    {H : G.Subgraph} (conn : H.Connected) (sub : H.verts ⊆ F)
    {a b : V} (ha : a ∈ H.verts) (hb : b ∈ H.verts) (edge : G.Adj a b) :
    H.Adj a b := by
  classical
  let i : H.coe →g G.induce F :=
    { toFun := fun v ↦ ⟨v.val,sub v.property⟩
      map_rel' := fun h ↦ H.adj_sub h }
  have inj : Function.Injective i := fun _ _ h ↦ Subtype.ext (congrArg (fun z : F ↦ z.val) h)
  obtain ⟨p⟩ := conn (⟨a,ha⟩ : H.verts) ⟨b,hb⟩
  let q := p.toPath
  have e : (G.induce F).Adj (i ⟨a,ha⟩) (i ⟨b,hb⟩) := edge
  have eq := forest.path_unique
    ⟨q.val.map i,Walk.map_isPath_of_injective inj q.property⟩ (Path.singleton e)
  have len := congrArg (fun r ↦ r.val.length) eq
  exact Walk.adj_of_length_eq_one (p := q.val) (by simpa [Path.singleton,Adj.toWalk] using len)

private theorem third_contact (T : Finset V) (three : 3 ≤ T.card) (a b : V) :
    ∃ w ∈ T, w ≠ a ∧ w ≠ b := by
  classical
  by_contra! neg
  have sub : T ⊆ {a,b} := fun x hx ↦ by
    by_cases h : x = a
    · simp [h]
    · simp [neg x hx h]
  have := card_le_card sub
  have := card_insert_le a ({b} : Finset V)
  simp only [card_singleton] at this
  omega

/-- If three vertices are forced on every cycle in the fill, every ambient
edge between vertices of the given cycle is already an edge of the cycle. -/
theorem chordless_of_forced_contacts {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    {T : Finset V} (three : 3 ≤ T.card)
    (forced : ∀ v (q : G.Walk v v), q.IsCycle →
      {z | z ∈ q.support} ⊆ vertexFill G {z | z ∈ c.support} → ∀ x ∈ T, x ∈ q.support)
    {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (e : G.Adj a b) :
    c.toSubgraph.Adj a b := by
  classical
  obtain ⟨w,hw,wa,wb⟩ := third_contact T three a b
  have incl := subset_vertexFill G {z | z ∈ c.support}
  obtain ⟨H,conn,sub,verts⟩ := cycle_connected_off_vertex G c hc (forced u c hc incl w hw)
  have forest := acyclic_off_forced_vertex G (fun v q hq h ↦ forced v q hq h w hw)
  apply sub.2
  apply adj_of_connected_in_forest G forest conn _ ((verts a).mpr ⟨ha,wa.symm⟩)
    ((verts b).mpr ⟨hb,wb.symm⟩) e
  exact fun z hz ↦ ⟨incl ((verts z).mp hz).1,((verts z).mp hz).2⟩

/-- Disjoint connected subgraphs of a forest cannot have crossing edges
with different endpoints in the first subgraph. -/
private theorem unique_forest_attachment {F : Set V} (forest : (G.induce F).IsAcyclic)
    {H J : G.Subgraph} (hconn : H.Connected) (jconn : J.Connected)
    (hsub : H.verts ⊆ F) (jsub : J.verts ⊆ F) (dis : Disjoint H.verts J.verts)
    {a b s t : V} (ha : a ∈ H.verts) (hb : b ∈ H.verts) (hs : s ∈ J.verts)
    (ht : t ∈ J.verts) (e : G.Adj a s) (e' : G.Adj b t) : b = a := by
  classical
  let P := (⊤ : G.Subgraph).induce {a,s}
  have all : (P ⊔ H ⊔ J).Connected := hconn.adj_union jconn ha hs e
  have sub : (P ⊔ H ⊔ J).verts ⊆ F := by
    intro z hz
    change (z ∈ ({a,s} : Set V) ∨ z ∈ H.verts) ∨ z ∈ J.verts at hz
    rcases hz with ((rfl | rfl) | h) | h
    · exact hsub ha
    · exact jsub hs
    · exact hsub h
    · exact jsub h
  have adj := adj_of_connected_in_forest G forest all sub
    (show b ∈ (P ⊔ H ⊔ J).verts from Or.inl (Or.inr hb))
    (show t ∈ (P ⊔ H ⊔ J).verts from Or.inr ht) e'
  rcases adj with (pair | h) | h
  · have mem : b ∈ ({a,s} : Set V) := P.edge_vert pair
    rcases mem with eq | eq
    · exact eq
    · exact (Set.disjoint_left.mp dis hb (eq ▸ hs)).elim
  · exact (Set.disjoint_left.mp dis (H.edge_vert h.symm) ht).elim
  · exact (Set.disjoint_left.mp dis hb (J.edge_vert h)).elim

theorem infinite_components_of_forced_contacts {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (cuts : NoFiniteShore G 2) {T : Finset V} (three : 3 ≤ T.card)
    (forced : ∀ v (q : G.Walk v v), q.IsCycle →
      {z | z ∈ q.support} ⊆ vertexFill G {z | z ∈ c.support} → ∀ x ∈ T, x ∈ q.support)
    (C : G.ComponentCompl {z | z ∈ c.support}) : (C : Set V).Infinite := by
  classical
  intro fin
  let K := c.support.toFinset
  have eq : (K : Set V) = {z | z ∈ c.support} := by ext; simp [K]
  have contacts : 2 < (K.filter fun x ↦ ∃ y ∈ C, G.Adj x y).card := by
    revert C
    rw [← eq]
    intro C fin
    exact cuts.lt_card_component_contacts G K C fin
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (lt_trans (by decide : 1 < 2) contacts)
  obtain ⟨ha,s,hs,e⟩ := mem_filter.mp ha
  obtain ⟨hb,t,ht,e'⟩ := mem_filter.mp hb
  obtain ⟨w,hw,wa,wb⟩ := third_contact T three a b
  have incl := subset_vertexFill G {z | z ∈ c.support}
  have wc := forced u c hc incl w hw
  obtain ⟨H,hconn,_,verts⟩ := cycle_connected_off_vertex G c hc wc
  let J := (⊤ : G.Subgraph).induce (C : Set V)
  have jconn : J.Connected := connected_induce_iff.mp (componentCompl_connected G C)
  have off (z) (hz : z ∈ C) : z ∉ c.support := hz.choose
  have filled (z) (hz : z ∈ C) : z ∈ vertexFill G {a | a ∈ c.support} := by
    apply (mem_vertexFill_iff_component_finite G (off z hz)).mpr
    obtain ⟨_,eqC⟩ := hz
    rwa [eqC]
  have forest := acyclic_off_forced_vertex G (fun v q hq h ↦ forced v q hq h w hw)
  apply ab.symm
  apply unique_forest_attachment G forest hconn jconn
    (fun z hz ↦ ⟨incl ((verts z).mp hz).1,((verts z).mp hz).2⟩)
    (fun z hz ↦ ⟨filled z hz,fun h ↦ off z hz (h ▸ wc)⟩)
    (Set.disjoint_left.mpr (fun _ hz hJ ↦ off _ hJ ((verts _).mp hz).1))
    ((verts a).mpr ⟨List.mem_toFinset.mp ha,wa.symm⟩)
    ((verts b).mpr ⟨List.mem_toFinset.mp hb,wb.symm⟩) hs ht e e'

/-- The cycle required at the start of the three-port argument: it is
induced, all complementary components are infinite, and every cycle
vertex has a neighbor in one of these components. -/
theorem exists_induced_cycle_infinite_exterior [LocallyFinite G] (conn : G.Connected)
    (cuts : NoFiniteShore G 2) (minDeg : ∀ v, 3 ≤ G.degree v)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → c.toSubgraph.Adj a b) ∧
      (∀ C : G.ComponentCompl {z | z ∈ c.support}, (C : Set V).Infinite) ∧
      ∀ a ∈ c.support, ∃ b ∉ c.support, G.Adj a b := by
  classical
  obtain ⟨u,c,hc,T,three,_,forced⟩ := exists_cycle_forced_contacts G conn cuts cyc
  have chord {a b} (ha : a ∈ c.support) (hb : b ∈ c.support) (e : G.Adj a b) := chordless_of_forced_contacts G c hc three forced ha hb e
  refine ⟨u,c,hc,fun _ ha _ hb e ↦ chord ha hb e,
    infinite_components_of_forced_contacts G c hc cuts three forced,?_⟩
  intro a ha
  by_contra! no
  have eq : G.neighborSet a = c.toSubgraph.neighborSet a := by
    ext b
    constructor
    · intro adj
      exact chord ha (by_contra (fun h ↦ no b h adj)) adj
    · exact fun h ↦ c.toSubgraph.adj_sub h
  have count := hc.ncard_neighborSet_toSubgraph_eq_two ha
  rw [← eq,Set.ncard_eq_toFinset_card'] at count
  have deg := minDeg a
  change (G.neighborFinset a).card = 2 at count
  rw [card_neighborFinset_eq_degree] at count
  omega

theorem single_escape_of_neighbor_in_infinite_component [DecidableEq V] [LocallyFinite G]
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ)
    (hlt : ρ < 1) (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G)
      (localLazyKernel G D) t u (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (K : Finset V) {u v : V} (out : v ∉ K) (edge : G.Adj u v)
    (inf : (G.componentComplMk (K := (K : Set V)) out : Set V).Infinite) :
    ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D K u n := by
  let b : {z : V | z ∉ K} := ⟨v,out⟩
  apply exists_pos_singleWalkAvoidMass_of_infinite_component G dpos cap hn hlt heat K b
    edge.toWalk (by simpa [Adj.toWalk] using out)
  let R := {w | (G.induce {z : V | z ∉ K}).Reachable b w}
  change R.Infinite
  intro fin
  apply inf
  apply (fin.image Subtype.val).subset
  rintro z ⟨hz,eq⟩
  exact ⟨⟨z,hz⟩,(ConnectedComponent.eq.mp eq).symm,rfl⟩

/-- Even after forbidding an additional small cut, some surviving root
reaches infinitely many endpoints without returning to the root set. -/
theorem NoFiniteShore.infinite_reach_off_roots [DecidableEq V] {b : ℕ}
    (cuts : NoFiniteShore G b) (K S : Finset V) (small : S.card ≤ b)
    (survives : (K \ S).Nonempty) :
    ∃ r ∈ K \ S, Set.Infinite {v | ∃ p : G.Walk r v, ∀ z ∈ p.support.tail, z ∉ K ∪ S} := by
  classical
  let R (r : V) : Set V := {v | ∃ p : G.Walk r v, ∀ z ∈ p.support.tail, z ∉ K ∪ S}
  by_contra! fail
  have finite (r : ↥(K \ S)) : (R r.val).Finite := Classical.not_not.mp (fail r.val r.property)
  let U := ⋃ r : ↥(K \ S), R r.val
  let fin : U.Finite := Set.finite_iUnion finite
  let F := fin.toFinset \ S
  have roots {r : V} (hr : r ∈ K \ S) : r ∈ F :=
    mem_sdiff.mpr ⟨fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,.nil,by simp⟩),
      (mem_sdiff.mp hr).2⟩
  obtain ⟨r,hr⟩ := survives
  obtain ⟨u,hu,v,hv,hs,e⟩ := cuts S F small
    (disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h').2 h) ⟨r,roots hr⟩
  have outK : v ∉ K := fun h ↦ hv (roots (mem_sdiff.mpr ⟨h,hs⟩))
  obtain ⟨a,p,avoid⟩ := Set.mem_iUnion.mp (fin.mem_toFinset.mp (mem_sdiff.mp hu).1)
  apply hv
  apply mem_sdiff.mpr
  refine ⟨fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨a,p.concat e,?_⟩),hs⟩
  intro z hz
  rw [Walk.concat_eq_append] at hz
  rcases (p.mem_tail_support_append_iff _).mp hz with old | last
  · exact avoid z old
  · obtain rfl : z = v := by simpa [Adj.toWalk] using last
    simp [outK,hs]

/-- On one induced cycle, each root escapes the cycle with uniformly
positive mass. Against any additional cut of size at most two, some
surviving root escapes both sets with uniformly positive mass. -/
theorem exists_cycle_single_escape_of_tail_control [DecidableEq V] [LocallyFinite G] (conn : G.Connected)
    (cuts : NoFiniteShore G 2) (minDeg : ∀ v, 3 ≤ G.degree v)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle)
    {D : ℕ} (control : WalkTailControl G D) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → c.toSubgraph.Adj a b) ∧
      (∀ r ∈ c.support, ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D c.support.toFinset r n) ∧
      ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ c.support.toFinset \ S, ∃ ε > 0,
        ∀ n, ε ≤ singleWalkAvoidMass G D (c.support.toFinset ∪ S) r n := by
  obtain ⟨u,c,hc,chord,inf,ext⟩ := exists_induced_cycle_infinite_exterior G conn cuts minDeg cyc
  let K := c.support.toFinset
  have eq : (K : Set V) = {z | z ∈ c.support} := by ext; simp [K]
  refine ⟨u,c,hc,chord,?_,?_⟩
  · intro r hr
    obtain ⟨v,hv,e⟩ := ext r hr
    have out : v ∉ K := by simpa [K] using hv
    apply control.escape K r
    have infinite := (eq ▸ inf : ∀ C : G.ComponentCompl (K : Set V), (C : Set V).Infinite)
      (G.componentComplMk (K := (K : Set V)) out)
    apply infinite.mono
    rintro z ⟨hz, same⟩
    let i := (SimpleGraph.Embedding.induce (G := G) {z | z ∉ K}).toHom
    obtain ⟨q⟩ := (ConnectedComponent.eq.mp same).symm
    refine ⟨e.toWalk.append (q.map i), fun w hw ↦ ?_⟩
    rcases (e.toWalk.mem_tail_support_append_iff _).mp hw with first | later
    · have eq : w = v := by simpa [Adj.toWalk] using first
      exact eq ▸ out
    · have mapped := List.mem_of_mem_tail later
      rw [Walk.support_map] at mapped
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp mapped
      exact a.property
  · intro S small
    have tail : c.support.tail.toFinset ⊆ K := fun _ hz ↦
      List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
    have bound := card_le_card tail
    rw [List.toFinset_card_of_nodup hc.support_nodup,List.length_tail,c.length_support] at bound
    have size := hc.three_le_length
    have diff := le_card_sdiff S K
    obtain ⟨r,hr,many⟩ := cuts.infinite_reach_off_roots G K S small (card_pos.mp (by omega))
    exact ⟨r,hr,control.escape (K ∪ S) r many⟩

theorem exists_cycle_single_escape [DecidableEq V] [LocallyFinite G] (conn : G.Connected)
    (cuts : NoFiniteShore G 2) (minDeg : ∀ v, 3 ≤ G.degree v)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ)
    (hlt : ρ < 1) (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G)
      (localLazyKernel G D) t u (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → c.toSubgraph.Adj a b) ∧
      (∀ r ∈ c.support, ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D c.support.toFinset r n) ∧
      ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ c.support.toFinset \ S, ∃ ε > 0,
        ∀ n, ε ≤ singleWalkAvoidMass G D (c.support.toFinset ∪ S) r n :=
  exists_cycle_single_escape_of_tail_control G conn cuts minDeg cyc
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat)

end Erdos64.ExpanderExactCycles
