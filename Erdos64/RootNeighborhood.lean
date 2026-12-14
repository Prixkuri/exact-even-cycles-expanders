import Erdos64.RootedTwoPaths

namespace Erdos64.ExpanderExactCycles

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Retain C and represent the attachment set D by a single vertex none.
Only edges with at least one retained endpoint enter this graph. -/
def attachmentGraph (G : SimpleGraph V) (C D : Set V) : SimpleGraph (Option C) where
  Adj
    | none, none => False
    | none, some b => ∃ d ∈ D, G.Adj d b.val
    | some a, none => ∃ d ∈ D, G.Adj d a.val
    | some a, some b => G.Adj a.val b.val
  symm := by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm
  loopless := by rintro (_ | a) <;> first | exact id | exact G.loopless _

/-- Collapsing D preserves the degree of a retained vertex whose original
neighbors all survive and at most one of them belongs to D. -/
theorem degree_attachmentGraph_ge [Fintype V] [DecidableRel G.Adj] {C D : Set V}
    [Fintype C] [DecidableRel (attachmentGraph G C D).Adj] (a : C)
    (covered : ∀ v, G.Adj a.val v → v ∈ C ∨ v ∈ D)
    (unique : ∀ u ∈ D, ∀ v ∈ D, G.Adj a.val u → G.Adj a.val v → u = v) :
    G.degree a.val ≤ (attachmentGraph G C D).degree (some a) := by
  classical
  let f (v : V) : Option C := if h : v ∈ C then some ⟨v,h⟩ else none
  rw [← G.card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    have e := (G.mem_neighborFinset ..).mp hv
    apply (mem_neighborFinset ..).mpr
    by_cases hc : v ∈ C
    · simpa only [f,dif_pos hc] using e
    · simpa only [f,dif_neg hc] using (show ∃ d ∈ D, G.Adj d a.val from
        ⟨v,(covered v e).resolve_left hc,e.symm⟩)
  · intro u hu v hv eq
    have eu := (G.mem_neighborFinset ..).mp hu
    have ev := (G.mem_neighborFinset ..).mp hv
    by_cases cu : u ∈ C <;> by_cases cv : v ∈ C <;> simp [f,cu,cv] at eq
    · exact eq
    · exact unique u ((covered u eu).resolve_left cu) v ((covered v ev).resolve_left cv) eu ev

/-- A path avoiding the collapsed vertex can be read on C without any
change to its ordered vertex list. -/
private theorem attachment_tail {C D : Set V} {a b : C}
    (p : (attachmentGraph G C D).Walk (some a) (some b)) (off : none ∉ p.support) :
    ∃ q : (G.induce C).Walk a b, q.support.map some = p.support := by
  generalize hs : some a = s at p
  generalize ht : some b = t at p
  induction p generalizing a b with
  | nil =>
    have eq := Option.some.inj (hs.trans ht.symm)
    subst b
    exact ⟨.nil,by simp [← hs]⟩
  | @cons s u t e p ih =>
    subst s
    subst t
    cases u with
    | none => exact False.elim (off (by simp))
    | some u =>
      obtain ⟨q,hq⟩ := ih rfl rfl (by intro h; exact off (by simp [h]))
      exact ⟨q.cons (show G.Adj a.val u.val from e),by simp [hq]⟩

/-- Each route from the collapsed vertex lifts through its own attachment
vertex. The same extra edge is counted for every choice. -/
theorem lift_attachment_path {C D : Set V} {x : V} {y : C} (ox : x ∉ C)
    (disj : Disjoint D C) (star : ∀ d ∈ D, G.Adj x d)
    (p : (attachmentGraph G C D).Walk none (some y)) (hp : p.IsPath) :
    ∃ q : G.Walk x y.val, q.IsPath ∧ q.length = p.length + 1 ∧ ∀ v ∈ q.support, v = x ∨ v ∈ D ∨ v ∈ C := by
  cases p with
  | @cons _ u _ e p =>
    cases u with
    | none => exact False.elim e
    | some u =>
      obtain ⟨path,off⟩ := (Walk.cons_isPath_iff ..).mp hp
      obtain ⟨q,eq⟩ := attachment_tail p off
      obtain ⟨d,hd,du⟩ := e
      let i := SimpleGraph.Embedding.induce (G := G) C
      let w := q.map i.toHom
      have simple : q.IsPath := by
        have h := path.support_nodup
        rw [← eq] at h
        exact (Walk.isPath_def _).mpr (List.Nodup.of_map _ h)
      have outside {a : V} (ha : a ∉ C) : a ∉ w.support := by
        rw [show w.support = _ from Walk.support_map ..]
        rintro mem
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
        exact ha v.property
      have dw := (Walk.cons_isPath_iff du w).mpr
        ⟨Walk.map_isPath_of_injective i.injective simple,outside (Set.disjoint_left.mp disj hd)⟩
      have xd := star d hd
      refine ⟨(w.cons du).cons xd,(Walk.cons_isPath_iff ..).mpr ⟨dw,by simp [xd.ne,outside ox]⟩,?_,?_⟩
      · have len := congrArg List.length eq
        simp at len
        simp [w,len]
      · intro v hv
        simp only [Walk.support_cons,List.mem_cons] at hv
        rcases hv with rfl | rfl | mem
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr (by_contra (fun h ↦ outside h mem)))

theorem hasTwoRootPaths_of_attachment {C D : Set V} {x : V} {y : C} (ox : x ∉ C)
    (disj : Disjoint D C) (star : ∀ d ∈ D, G.Adj x d)
    (h : HasTwoRootPaths (attachmentGraph G C D) none (some y)) : HasTwoRootPaths G x y.val := by
  obtain ⟨p,q,hp,hq,short,gap⟩ := h
  obtain ⟨p',hp',lp,_⟩ := lift_attachment_path ox disj star p hp
  obtain ⟨q',hq',lq,_⟩ := lift_attachment_path ox disj star q hq
  exact ⟨p',q',hp',hq',by omega,by omega⟩

/-- The retained component stays connected after deleting the collapsed
vertex. For every other deletion, project a path in the original graph. -/
theorem attachment_completion_twoConnected {C D : Set V} {y : C} {x : V}
    (conn : PortTwoConnected G) (inside : (G.induce C).Connected) (ox : x ∉ C)
    (size : 3 ≤ Nat.card (Option C))
    (boundary : ∀ a : C, ∀ b ∉ C, G.Adj a.val b → a = y ∨ b ∈ D) :
    PortTwoConnected (attachmentGraph G C D ⊔ SimpleGraph.edge none (some y)) := by
  classical
  let A := attachmentGraph G C D ⊔ SimpleGraph.edge none (some y)
  let f (v : V) : Option C := if h : v ∈ C then some ⟨v,h⟩ else none
  have onto : Function.Surjective f := by
    rintro (_ | v)
    · exact ⟨x,by simp [f,ox]⟩
    · exact ⟨v.val,by simp [f,v.property]⟩
  have step {a b} (e : G.Adj a b) : f a = f b ∨ A.Adj (f a) (f b) := by
    have cross (u v : V) (hu : u ∈ C) (hv : v ∉ C) (uv : G.Adj u v) : A.Adj (f u) (f v) := by
      simp only [f,dif_pos hu,dif_neg hv]
      rcases boundary ⟨u,hu⟩ v hv uv with eq | hd
      · right
        exact (SimpleGraph.edge_adj ..).mpr ⟨Or.inr ⟨congrArg some eq,rfl⟩,by simp⟩
      · exact Or.inl ⟨v,hd,uv.symm⟩
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · right; simp only [f,dif_pos ha,dif_pos hb]; exact Or.inl e
    · exact Or.inr (cross a b ha hb e)
    · exact Or.inr (cross b a hb ha e.symm).symm
    · simp [f,ha,hb]
  refine ⟨size,connected_of_edge_projection conn.connected f onto (fun _ _ h ↦ step h),?_⟩
  rintro (_ | z)
  · let lift (a : C) : (({none} : Set (Option C))ᶜ : Set (Option C)) := ⟨some a,by simp⟩
    apply connected_of_edge_projection inside lift
    · rintro ⟨_ | a,ha⟩
      · exact False.elim (ha rfl)
      · exact ⟨a,rfl⟩
    · intro a b e
      exact Or.inr (Or.inl e)
  · have neq (a : (({z.val} : Set V)ᶜ : Set V)) : f a.val ≠ some z := by
      by_cases h : a.val ∈ C
      · simpa [f,h,Subtype.ext_iff] using (show a.val ≠ z.val from a.property)
      · simp [f,h]
    let lift (a : (({z.val} : Set V)ᶜ : Set V)) : (({some z} : Set (Option C))ᶜ : Set (Option C)) :=
      ⟨f a.val,neq a⟩
    apply connected_of_edge_projection (conn.delete_connected z.val) lift
    · intro b
      obtain ⟨a,ha⟩ := onto b.val
      have az : a ≠ z.val := by
        rintro rfl
        exact b.property (by simpa [f,z.property] using ha.symm)
      exact ⟨⟨a,az⟩,Subtype.ext ha⟩
    · intro a b e
      exact (step (show G.Adj a.val b.val from e)).imp (fun h ↦ Subtype.ext h) id

universe w

private theorem paths_in_attachment {V : Type w} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S D : Set V} {x m : V}
    (conn : PortTwoConnected G) (deg : ∀ v, 3 ≤ G.degree v) (b t : S) (bt : b ≠ t)
    (ox : x ∉ S) (xm : x ≠ m) (om : m ∉ S) (inside : (G.induce S).Connected)
    (boundary : ∀ a : S, ∀ v ∉ S, G.Adj a.val v → a = b ∨ v ∈ D)
    (unique : ∀ a : S, a ≠ b → ∀ u ∈ D, ∀ v ∈ D, G.Adj a.val u → G.Adj a.val v → u = v)
    (ih : SmallerRootedPaths.{w} (Nat.card V)) :
    HasTwoRootPaths (attachmentGraph G S D) none (some b) := by
  classical
  have siz : 3 ≤ Nat.card (Option S) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.two_lt_card_iff.mpr ⟨none,some b,some t,by simp,by simp,
      fun e ↦ bt (Option.some.inj e)⟩
  let emb : Option S → V := fun a ↦ a.elim x Subtype.val
  have inj : Function.Injective emb := by
    rintro (_ | a) (_ | b') eq
    · rfl
    · exact False.elim (ox ((show x = b'.val from eq).symm ▸ b'.property))
    · exact False.elim (ox ((show a.val = x from eq) ▸ a.property))
    · exact congrArg some (Subtype.ext eq)
  have lt : Nat.card (Option S) < Nat.card V := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective emb inj
    intro onto
    obtain ⟨_ | a,h⟩ := onto m
    · exact xm h
    · exact om ((show a.val = m from h) ▸ a.property)
  let A := attachmentGraph G S D
  let B := A ⊔ SimpleGraph.edge none (some b)
  have ac : PortTwoConnected B := attachment_completion_twoConnected conn inside ox siz boundary
  have ab : B.Adj none (some b) := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩)
  have ad (z : Option S) (hz : z ≠ none) (hb : z ≠ some b) : 3 ≤ B.degree z := by
    obtain _ | a := z
    · contradiction
    have ne : a ≠ b := fun eq ↦ hb (congrArg some eq)
    apply (deg a.val).trans
    apply (degree_attachmentGraph_ge a ?_ (unique a ne)).trans
      (A.degree_le_of_le (v := some a) (show A ≤ B from le_sup_left))
    intro v e
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · exact Or.inr ((boundary a v hv e).resolve_left ne)
  exact hasTwoRootPaths_of_completion (ih _ lt B none (some b) ac ab ad)

/-- Contract the neighborhood at x, keeping the component containing y.
A neighbor of y outside the closed neighborhood ensures that the component
contains at least two vertices. -/
theorem paths_of_external_neighbor {V : Type w} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y d t : V} (xy : G.Adj x y) (xd : G.Adj x d) (dy : d ≠ y)
    (yt : G.Adj y t) (tx : t ≠ x) (outside : ¬G.Adj x t)
    (conn : PortTwoConnected G) (deg : ∀ v, 3 ≤ G.degree v) (sq : NoRootSquare G x y)
    (ih : SmallerRootedPaths.{w} (Nat.card V)) : HasTwoRootPaths G x y := by
  classical
  let D := {v | G.Adj x v ∧ v ≠ y}
  let K : Set V := insert x D
  have yK : y ∉ K := by simp [K,D,xy.ne.symm]
  let C := G.componentComplMk yK
  let S : Set V := C
  have ys : y ∈ S := G.componentComplMk_mem _
  let b : S := ⟨y,ys⟩
  have tK : t ∉ K := by simp [K,D,tx,outside]
  have ts : t ∈ S := ComponentCompl.mem_of_adj y t ys tK yt
  have ox : x ∉ S := fun h ↦ ComponentCompl.notMem_of_mem h (Set.mem_insert x D)
  have dD : d ∈ D := ⟨xd,dy⟩
  have dis : Disjoint D S := Set.disjoint_left.mpr fun _ h hs ↦
    ComponentCompl.notMem_of_mem hs (Set.mem_insert_of_mem x h)
  have inside : (G.induce S).Connected := by
    apply connected_of_edge_projection C.connected_toSimpleGraph
      (fun a ↦ (⟨a.val.val,a.val.property,a.property⟩ : S))
    · rintro ⟨a,ha,eq⟩
      exact ⟨⟨⟨a,ha⟩,eq⟩,rfl⟩
    · exact fun _ _ e ↦ Or.inr e
  have boundary (a : S) (v : V) (hv : v ∉ S) (e : G.Adj a.val v) : a = b ∨ v ∈ D := by
    have vk : v ∈ K := by
      by_contra h
      exact hv (ComponentCompl.mem_of_adj _ _ a.property h e)
    rcases vk with eq | hd
    · left
      apply Subtype.ext
      by_contra ne
      exact ComponentCompl.notMem_of_mem a.property (Set.mem_insert_of_mem x ⟨eq ▸ e.symm,ne⟩)
    · exact Or.inr hd
  apply hasTwoRootPaths_of_attachment (y := b) ox dis (fun _ h ↦ h.1)
  apply paths_in_attachment conn deg b ⟨t,ts⟩ (fun e ↦ yt.ne (congrArg Subtype.val e))
    ox xd.ne (fun h ↦ Set.disjoint_left.mp dis dD h) inside boundary _ ih
  intro a ne u hu v hv eu ev
  exact sq a.val (fun eq ↦ ox (eq ▸ a.property)) (fun eq ↦ ne (Subtype.ext eq)) u v hu.2 hv.2 hu.1 hv.1 eu ev

private theorem third_neighbor [Fintype V] [DecidableRel G.Adj] (z u v : V) (deg : 3 ≤ G.degree z) :
    ∃ a, G.Adj z a ∧ a ≠ u ∧ a ≠ v := by
  classical
  by_contra! no
  have sub : G.neighborFinset z ⊆ {u,v} := by
    intro a ha
    by_cases eq : a = u
    · simp [eq]
    · simp [no a ((G.mem_neighborFinset ..).mp ha) eq]
  have bound := Finset.card_le_card sub
  rw [card_neighborFinset_eq_degree] at bound
  have two := Finset.card_insert_le u ({v} : Finset V)
  simp only [Finset.card_singleton] at two
  omega

/-- If the two terminals have identical other neighbors, keep one common
neighbor as an endpoint and collapse the remaining attachments. -/
private theorem paths_of_twin_roots {V : Type w} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (xy : G.Adj x y)
    (conn : PortTwoConnected G) (deg : ∀ v, 3 ≤ G.degree v)
    (tri : IndependentRootNeighbors G x y) (sq : NoRootSquare G x y)
    (twins : ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z))
    (ih : SmallerRootedPaths.{w} (Nat.card V)) : HasTwoRootPaths G x y := by
  classical
  obtain ⟨d,xd,dx,dy⟩ := third_neighbor x x y (deg x)
  obtain ⟨t,dt,tx,ty⟩ := third_neighbor d x y (deg d)
  have nxt : ¬G.Adj x t := fun xt ↦ tri d t dy ty xd xt dt
  let K : Set V := {v | v = x ∨ G.Adj x v}
  have tK : t ∉ K := fun h ↦ h.elim tx nxt
  let C := G.componentComplMk tK
  let S : Set V := insert d (C : Set V)
  let D : Set V := {v | G.Adj x v ∧ v ≠ y ∧ v ≠ d}
  let b : S := ⟨d,Or.inl rfl⟩
  have tc : t ∈ C := G.componentComplMk_mem _
  have ts : t ∈ S := Or.inr tc
  have ox : x ∉ S := fun h ↦ h.elim dx.symm (fun hc ↦ ComponentCompl.notMem_of_mem hc (Or.inl rfl))
  have oy : y ∉ S := fun h ↦ h.elim dy.symm (fun hc ↦ ComponentCompl.notMem_of_mem hc (Or.inr xy))
  have dis : Disjoint D S := Set.disjoint_left.mpr fun v hv hs ↦
    hs.elim hv.2.2 (fun hc ↦ ComponentCompl.notMem_of_mem hc (Or.inr hv.1))
  have star (z) (hz : z ∈ D) : G.Adj y z := (twins z hz.1.ne.symm hz.2.1).mp hz.1
  have inside : (G.induce S).Connected := by
    let i : C.toSimpleGraph →g G.induce S :=
      { toFun := fun a ↦ ⟨a.val.val,Or.inr ⟨a.val.property,a.property⟩⟩
        map_rel' := fun e ↦ e }

    let t' : ↥(SimpleGraph.ConnectedComponent.supp C) := by exact ⟨⟨t,tK⟩,rfl⟩
    have reach (a : S) : (G.induce S).Reachable b a := by
      rcases a.property with eq | ⟨ha,eq⟩
      · exact (show b = a from Subtype.ext eq.symm) ▸ (.rfl (u := b))
      · let z : ↥(SimpleGraph.ConnectedComponent.supp C) := ⟨⟨a.val,ha⟩,eq⟩
        exact (show (G.induce S).Adj b (i t') from dt).reachable.trans
          ((C.connected_toSimpleGraph.preconnected t' z).map i)
    haveI : Nonempty S := ⟨b⟩
    exact {preconnected := fun u v ↦ (reach u).symm.trans (reach v)}
  have boundary (a : S) (v : V) (hv : v ∉ S) (e : G.Adj a.val v) : a = b ∨ v ∈ D := by
    rcases a.property with eq | hc
    · exact Or.inl (Subtype.ext eq)
    right
    have ak := ComponentCompl.notMem_of_mem hc
    have ax : a.val ≠ x := fun eq ↦ ak (Or.inl eq)
    have ay : a.val ≠ y := fun eq ↦ ak (eq ▸ Or.inr xy)
    have vk : v ∈ K := by
      by_contra no
      exact hv (Or.inr (ComponentCompl.mem_of_adj _ _ hc no e))
    refine ⟨vk.resolve_left (fun eq ↦ ak (Or.inr (eq ▸ e.symm))),?_,fun eq ↦ hv (Or.inl eq)⟩
    rintro rfl
    exact ak (Or.inr ((twins _ ax ay).mpr e.symm))
  have paths := paths_in_attachment conn deg b ⟨t,ts⟩ (fun eq ↦ dt.ne (congrArg Subtype.val eq))
    ox xy.ne oy inside boundary (fun a _ u hu v hv eu ev ↦
      sq a.val (fun eq ↦ ox (eq ▸ a.property)) (fun eq ↦ oy (eq ▸ a.property))
        u v hu.2.1 hv.2.1 hu.1 hv.1 eu ev) ih
  have lift (p : (attachmentGraph G S D).Walk none (some b)) (hp : p.IsPath) :
      ∃ q : G.Walk y x, q.IsPath ∧ q.length = p.length + 2 := by
    obtain ⟨q,hq,len,mem⟩ := lift_attachment_path oy dis star p hp
    have off : x ∉ q.support := by
      intro h
      rcases mem _ h with eq | hd | hs
      · exact xy.ne eq
      · exact G.loopless x hd.1
      · exact ox hs
    exact ⟨q.concat xd.symm,hq.concat off xd.symm,by simp [len]⟩
  obtain ⟨p,q,hp,hq,short,gap⟩ := paths
  obtain ⟨p',hp',lp⟩ := lift p hp
  obtain ⟨q',hq',lq⟩ := lift q hq
  exact HasTwoRootPaths.symm ⟨p',q',hp',hq',by omega,by omega⟩

theorem finiteRootedTwoPathTarget : FiniteRootedTwoPathTarget.{w} := by
  apply finiteRootedTwoPathTarget_of_root_deletions_induction
  intro U _ A _ conn deg x y xy rx ry ih
  classical
  rcases path_or_sparse_root conn xy.ne rx with h | ⟨tri,sq⟩
  · exact h
  rcases path_or_sparse_root conn xy.ne.symm ry with h | ⟨_,sq'⟩
  · exact h.symm
  by_cases ex : ∃ t, A.Adj y t ∧ t ≠ x ∧ ¬A.Adj x t
  · obtain ⟨t,yt,tx,xt⟩ := ex
    obtain ⟨d,xd,_,dy⟩ := third_neighbor x x y (deg x)
    exact paths_of_external_neighbor xy xd dy yt tx xt conn deg sq ih
  by_cases ey : ∃ t, A.Adj x t ∧ t ≠ y ∧ ¬A.Adj y t
  · obtain ⟨t,xt,ty,yt⟩ := ey
    obtain ⟨d,yd,_,dx⟩ := third_neighbor y y x (deg y)
    exact (paths_of_external_neighbor xy.symm yd dx xt ty yt conn deg sq' ih).symm
  push_neg at ex ey
  exact paths_of_twin_roots xy conn deg tri sq (fun z zx zy ↦ ⟨fun h ↦ ey z h zy,fun h ↦ ex z h zx⟩) ih

/-- The limit-graph escape theorem, with the finite rooted path input discharged. -/
theorem escapeArcTarget {V : Type w} [Infinite V] (G : SimpleGraph V) [LocallyFinite G]
    (D : ℕ) (ρ : ℝ) : EscapeArcTarget G D ρ :=
  escapeArcTarget_of_finite_rooted_two_paths G D ρ finiteRootedTwoPathTarget

end Erdos64.ExpanderExactCycles