import Erdos64.ExpanderCyclePorts

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- A simple path with at least two edges never uses the edge joining
its own endpoints, even when that edge belongs to the ambient graph. -/
theorem path_avoids_root_edge {x y : V} (p : G.Walk x y) (hp : p.IsPath) (len : 2 ≤ p.length) :
    s(x,y) ∉ p.edges := by
  cases p with
  | nil => simp at len
  | @cons x u y e q =>
    obtain ⟨path,off⟩ := (Walk.cons_isPath_iff e q).mp hp
    intro h
    rcases List.mem_cons.mp h with eq | h
    · have uy : y = u := by simpa [Sym2.eq_iff,e.ne] using eq
      subst y
      obtain rfl := (Walk.isPath_iff_eq_nil q).mp path
      simp at len
    · exact off (q.fst_mem_support_of_mem_edges h)

/-- Transfer a path in the root-edge completion back to the original
graph with the very same edge sequence. -/
theorem path_in_original_of_completion {x y : V} (p : (G ⊔ SimpleGraph.edge x y).Walk x y)
    (hp : p.IsPath) (len : 2 ≤ p.length) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.edges = p.edges ∧ q.length = p.length := by
  have all (e) (he : e ∈ p.edges) : e ∈ G.edgeSet := by
    have h := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at h
    apply h.resolve_right
    intro h'
    have eq : e = s(x,y) := by
      rw [SimpleGraph.edge,edgeSet_fromEdgeSet] at h'
      exact h'.1
    exact path_avoids_root_edge p hp len (eq ▸ he)
  exact ⟨p.transfer G all,hp.transfer all,p.edges_transfer all,p.length_transfer all⟩

/-- Two admissible paths with the paper's lower bound on the shorter path. -/
def HasTwoRootPaths (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ p q : G.Walk x y, p.IsPath ∧ q.IsPath ∧ 2 ≤ p.length ∧
    (q.length = p.length+1 ∨ q.length = p.length+2)

theorem hasTwoRootPaths_of_completion {x y : V}
    (h : HasTwoRootPaths (G ⊔ SimpleGraph.edge x y) x y) : HasTwoRootPaths G x y := by
  obtain ⟨p,q,hp,hq,minLen,gap⟩ := h
  obtain ⟨p',hp',_,len₀⟩ := path_in_original_of_completion p hp minLen
  obtain ⟨q',hq',_,len₁⟩ := path_in_original_of_completion q hq (by omega)
  exact ⟨p',q',hp',hq',len₀.symm ▸ minLen,by rwa [len₀,len₁]⟩

theorem HasTwoRootPaths.symm {x y : V} (h : HasTwoRootPaths G x y) : HasTwoRootPaths G y x := by
  obtain ⟨p,q,hp,hq,minLen,gap⟩ := h
  exact ⟨p.reverse,q.reverse,hp.reverse,hq.reverse,by simpa using minLen,by simpa using gap⟩

/-- Connectivity conditions on the graph after the root edge is present. -/
structure PortTwoConnected (G : SimpleGraph V) : Prop where
  size : 3 ≤ Nat.card V
  connected : G.Connected
  delete_connected : ∀ z : V, (G.induce {z}ᶜ).Connected

theorem connected_of_edge_projection {U W : Type*} {A : SimpleGraph U} {B : SimpleGraph W}
    (conn : A.Connected) (f : U → W) (onto : Function.Surjective f)
    (step : ∀ ⦃u v⦄, A.Adj u v → f u = f v ∨ B.Adj (f u) (f v)) : B.Connected := by
  have reach {u v} (p : A.Walk u v) : B.Reachable (f u) (f v) := by
    induction p with
    | nil => exact .rfl
    | cons e _ ih =>
      rcases step e with eq | edge
      · exact eq.symm ▸ ih
      · exact edge.reachable.trans ih
  obtain ⟨u⟩ := conn.nonempty
  haveI : Nonempty W := ⟨f u⟩
  refine { preconnected := fun a b ↦ ?_ }
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  exact reach (conn.preconnected x y).some

/-- Suppress a vertex x whose two neighbors are y and z. When another
vertex is deleted, project x to a surviving neighbor. Every old edge
projects either to a new edge or to a single vertex. -/
private theorem suppress_root_connected {x y z : V} (yx : y ≠ x) (zx : z ≠ x)
    (neighbors : ∀ b, G.Adj x b → b = y ∨ b = z)
    {W : Type*} (A : SimpleGraph W) (conn : A.Connected) (val : W → V)
    (edges : ∀ ⦃a b⦄, A.Adj a b → G.Adj (val a) (val b))
    (keep : Set {v : V // v ≠ x})
    (covered : ∀ b : keep, ∃ a, val a = b.val.val)
    (retained : ∀ a, ∀ h : val a ≠ x, (⟨val a,h⟩ : {v : V // v ≠ x}) ∈ keep)
    (r : keep) (root : r.val.val = y ∨ r.val.val = z) :
    (((G.induce {v | v ≠ x}) ⊔ SimpleGraph.edge ⟨y,yx⟩ ⟨z,zx⟩).induce keep).Connected := by
  classical
  let f (a : W) : keep := if h : val a = x then r else ⟨⟨val a,h⟩,retained a h⟩
  apply connected_of_edge_projection conn f
  · intro b
    obtain ⟨a,eq⟩ := covered b
    exact ⟨a,by apply Subtype.ext; apply Subtype.ext; simp [f,eq,b.val.property]⟩
  · intro a b adj
    have e := edges adj
    have atRoot (s : keep) (hs : s.val.val = y ∨ s.val.val = z) :
        r = s ∨ (SimpleGraph.edge (⟨y,yx⟩ : {v : V // v ≠ x}) ⟨z,zx⟩).Adj r.val s.val := by
      by_cases eq : r.val.val = s.val.val
      · exact Or.inl (Subtype.ext (Subtype.ext eq))
      · right
        rw [SimpleGraph.edge_adj]
        simp only [Subtype.ext_iff]
        grind
    by_cases ha : val a = x
    · by_cases hb : val b = x
      · simp [f,ha,hb]
      · have alt := atRoot ⟨⟨val b,hb⟩,retained b hb⟩ (neighbors _ (ha ▸ e))
        simpa [f,ha,hb] using alt.imp_right (fun h ↦ Or.inr h :
          _ → (G.induce {v | v ≠ x} ⊔ SimpleGraph.edge ⟨y,yx⟩ ⟨z,zx⟩).Adj r.val ⟨val b,hb⟩)
    · by_cases hb : val b = x
      · have alt := atRoot ⟨⟨val a,ha⟩,retained a ha⟩ (neighbors _ (hb ▸ e.symm))
        rcases alt with eq | edge
        · exact Or.inl (by simpa [f,ha,hb] using eq.symm)
        · right
          simp only [f,dif_neg ha,dif_pos hb]
          exact Or.inr edge.symm
      · right
        simp only [f,dif_neg ha,dif_neg hb]
        exact Or.inl e

private theorem suppress_root_twoConnected {x y z : V} (conn : PortTwoConnected G)
    (yx : y ≠ x) (zx : z ≠ x) (yz : y ≠ z) (neighbors : ∀ b, G.Adj x b → b = y ∨ b = z)
    (large : 3 ≤ Nat.card {v : V // v ≠ x}) :
    PortTwoConnected (G.induce {v | v ≠ x} ⊔ SimpleGraph.edge ⟨y,yx⟩ ⟨z,zx⟩) := by
  classical
  refine ⟨large,(conn.delete_connected x).mono le_sup_left,fun t ↦ ?_⟩
  let keep : Set {v : V // v ≠ x} := {t}ᶜ
  have chooseRoot : ∃ r : keep, r.val.val = y ∨ r.val.val = z := by
    by_cases h : y = t.val
    · have ne : (⟨z,zx⟩ : {v : V // v ≠ x}) ≠ t := fun eq ↦ yz (h.trans (congrArg Subtype.val eq).symm)
      exact ⟨⟨⟨z,zx⟩,ne⟩,Or.inr rfl⟩
    · exact ⟨⟨⟨y,yx⟩,fun eq ↦ h (congrArg Subtype.val eq)⟩,Or.inl rfl⟩
  obtain ⟨r,hr⟩ := chooseRoot
  apply suppress_root_connected yx zx neighbors _ (conn.delete_connected t.val) Subtype.val
    (fun _ _ h ↦ h) keep _ _ r hr
  · intro b
    exact ⟨⟨b.val.val,fun e ↦ b.property (Subtype.ext e)⟩,rfl⟩
  · intro a hx
    exact fun e ↦ a.property (congrArg Subtype.val e)

private theorem extend_at_root {x y z : V} (yx : y ≠ x) (zx : z ≠ x)
    (edge : G.Adj x z) (h : HasTwoRootPaths (G.induce {v | v ≠ x}) ⟨z,zx⟩ ⟨y,yx⟩) :
    HasTwoRootPaths G x y := by
  obtain ⟨p,q,hp,hq,short,gap⟩ := h
  let i := SimpleGraph.Embedding.induce (G := G) {v | v ≠ x}
  have lift {a b} (w : (G.induce {v | v ≠ x}).Walk a b) (path : w.IsPath) :
      (w.map i.toHom).IsPath ∧ x ∉ (w.map i.toHom).support := by
    refine ⟨Walk.map_isPath_of_injective i.injective path,?_⟩
    rw [Walk.support_map]
    rintro mem
    obtain ⟨v,_,eq⟩ := List.mem_map.mp mem
    exact v.property eq
  refine ⟨(p.map i.toHom).cons edge,(q.map i.toHom).cons edge,
    (Walk.cons_isPath_iff ..).mpr (lift p hp),(Walk.cons_isPath_iff ..).mpr (lift q hq),?_,?_⟩
  · simp; omega
  · simp; omega

private theorem card_off_root [Fintype V] (x : V) :
    Nat.card {v : V // v ≠ x} = Fintype.card V - 1 := by
  classical
  change Nat.card (({x} : Set V)ᶜ : Set V) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_compl_set]
  simp

private theorem suppress_low_root [Fintype V] [DecidableRel G.Adj] {x y : V}
    (conn : PortTwoConnected G) (xy : G.Adj x y) (low : G.degree x < 3)
    (deg : ∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v)
    (smaller : ∀ (A : SimpleGraph {v : V // v ≠ x}) [DecidableRel A.Adj] (a b),
      PortTwoConnected A → A.Adj a b → (∀ v, v ≠ a → v ≠ b → 3 ≤ A.degree v) →
      HasTwoRootPaths A a b) : HasTwoRootPaths G x y := by
  classical
  have size := conn.size
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨w,wx,wy⟩ : ∃ w : V, w ≠ x ∧ w ≠ y := by
    by_contra! h
    have sub : (univ : Finset V) ⊆ {x,y} := by
      intro v _
      by_cases eq : v = x
      · simp [eq]
      · simp [h v eq]
    have bound := card_le_card sub
    simp [xy.ne] at bound
    omega
  have four := (deg w wx wy).trans_lt (G.degree_lt_card_verts w)
  let a : ({y}ᶜ : Set V) := ⟨x,xy.ne⟩
  let b : ({y}ᶜ : Set V) := ⟨w,wy⟩
  obtain ⟨p⟩ := (conn.delete_connected y).preconnected a b
  have n := Walk.not_nil_of_ne (p := p) (fun e ↦ wx (congrArg Subtype.val e).symm)
  let z := p.snd.val
  have xz : G.Adj x z := p.adj_snd n
  have zy : z ≠ y := p.snd.property
  have pair : ({y,z} : Finset V) = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,xy,xz]
    · rw [card_neighborFinset_eq_degree]
      simp [zy.symm]
      omega
  have all (v) (e : G.Adj x v) : v = y ∨ v = z := by
    have mem := (G.mem_neighborFinset x v).mpr e
    rwa [← pair,mem_insert,mem_singleton] at mem
  let T := {v : V | v ≠ x}
  let z' : T := ⟨z,xz.ne.symm⟩
  let y' : T := ⟨y,xy.ne.symm⟩
  let A := G.induce T ⊔ SimpleGraph.edge y' z'
  have card : Nat.card T = Fintype.card V - 1 := card_off_root x
  have ac : PortTwoConnected A := suppress_root_twoConnected conn xy.ne.symm xz.ne.symm zy.symm all
    (show 3 ≤ Nat.card T by omega)
  have adj : A.Adj y' z' := Or.inr ((SimpleGraph.edge_adj ..).mpr
    ⟨Or.inl ⟨rfl,rfl⟩,fun eq ↦ zy (congrArg Subtype.val eq).symm⟩)
  have ad (v : T) (ny : v ≠ y') (nz : v ≠ z') : 3 ≤ A.degree v := by
    have vy : v.val ≠ y := fun eq ↦ ny (Subtype.ext eq)
    have vz : v.val ≠ z := fun eq ↦ nz (Subtype.ext eq)
    have ns : G.neighborSet v.val ⊆ T := by
      rintro t e rfl
      exact (all _ e.symm).elim vy vz
    have orig := G.degree_induce_of_neighborSet_subset (s := T) ns
    exact (orig.symm ▸ deg v.val v.property vy).trans
      ((G.induce T).degree_le_of_le (v := v) (show G.induce T ≤ A from le_sup_left))
  have paths := hasTwoRootPaths_of_completion (smaller A y' z' ac adj ad)
  exact extend_at_root xy.ne.symm xz.ne.symm xz paths.symm

/-- The residual finite problem after suppressing low-degree terminals:
both ends of the specified edge now obey the same minimum degree bound
as every other vertex. -/
def FiniteEdgeTwoPathTarget.{w} : Prop :=
  ∀ (U : Type w) [Fintype U] (A : SimpleGraph U) [DecidableRel A.Adj],
    PortTwoConnected A → (∀ v, 3 ≤ A.degree v) → ∀ x y, A.Adj x y → HasTwoRootPaths A x y

universe w

private theorem triangle_extension {x a b y : V} (xa : G.Adj x a) (xb : G.Adj x b)
    (ba : G.Adj b a) (ay : a ≠ y) (p : G.Walk a y) (path : p.IsPath)
    (off : x ∉ p.support) (skip : b ∉ p.support) : HasTwoRootPaths G x y := by
  have pos : 0 < p.length := by cases p <;> simp_all
  refine ⟨p.cons xa,(p.cons ba).cons xb,(Walk.cons_isPath_iff ..).mpr ⟨path,off⟩,
    (Walk.cons_isPath_iff ..).mpr ⟨(Walk.cons_isPath_iff ..).mpr ⟨path,skip⟩,?_⟩,?_,?_⟩
  · simp [xb.ne,off]
  · simp; omega
  · exact Or.inl rfl

/-- A triangle through one terminal and avoiding the other supplies a one-edge
detour on a simple route from the triangle to the other terminal. -/
theorem hasTwoRootPaths_of_root_triangle {x y a b : V} (conn : PortTwoConnected G)
    (xy : x ≠ y) (ay : a ≠ y) (by' : b ≠ y) (xa : G.Adj x a) (xb : G.Adj x b)
    (ab : G.Adj a b) : HasTwoRootPaths G x y := by
  classical
  let i := SimpleGraph.Embedding.induce (G := G) ({x}ᶜ : Set V)
  obtain ⟨w,hw⟩ := (conn.delete_connected x).exists_isPath ⟨a,xa.ne.symm⟩ ⟨y,xy.symm⟩
  let p : G.Walk a y := w.map i.toHom
  have hp : p.IsPath := Walk.map_isPath_of_injective i.injective hw
  have off : x ∉ p.support := by
    rw [show p.support = _ from Walk.support_map ..]
    rintro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    exact v.property eq
  by_cases hit : b ∈ p.support
  · obtain ⟨l,r,_,hr,eq⟩ := hp.mem_support_iff_exists_append.mp hit
    rw [eq] at hp off
    exact triangle_extension xb xa ab by' r hr
      (fun h ↦ off ((Walk.mem_support_append_iff ..).mpr (Or.inr h)))
      (fun h ↦ hp.ne_of_mem_support_of_append ab.ne l.start_mem_support h rfl)
  · exact triangle_extension xa xb ab.symm ay p hp off hit

/-- The remaining edge case has independent neighborhoods at both endpoints
after the specified edge is removed. -/
def IndependentRootNeighbors (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ a b, a ≠ y → b ≠ y → G.Adj x a → G.Adj x b → ¬ G.Adj a b

theorem finiteEdgeTwoPathTarget_of_independent_root_neighbors
    (core : ∀ (U : Type w) [Fintype U] (A : SimpleGraph U) [DecidableRel A.Adj],
      PortTwoConnected A → (∀ v, 3 ≤ A.degree v) → ∀ x y, A.Adj x y →
      IndependentRootNeighbors A x y → IndependentRootNeighbors A y x → HasTwoRootPaths A x y) :
    FiniteEdgeTwoPathTarget.{w} := by
  classical
  intro U _ A _ conn deg x y xy
  by_cases hx : IndependentRootNeighbors A x y
  · by_cases hy : IndependentRootNeighbors A y x
    · exact core U A conn deg x y xy hx hy
    · unfold IndependentRootNeighbors at hy
      push_neg at hy
      obtain ⟨a,b,ax,bx,ya,yb,ab⟩ := hy
      exact (hasTwoRootPaths_of_root_triangle conn xy.ne.symm ax bx ya yb ab).symm
  · unfold IndependentRootNeighbors at hx
    push_neg at hx
    obtain ⟨a,b,ay,by',xa,xb,ab⟩ := hx
    exact hasTwoRootPaths_of_root_triangle conn xy.ne ay by' xa xb ab

private theorem square_extension {x a b c y : V} (xa : G.Adj x a) (xb : G.Adj x b)
    (bc : G.Adj b c) (ca : G.Adj c a) (xc : x ≠ c) (ay : a ≠ y)
    (p : G.Walk a y) (path : p.IsPath) (ox : x ∉ p.support)
    (ob : b ∉ p.support) (oc : c ∉ p.support) : HasTwoRootPaths G x y := by
  have pos : 0 < p.length := by cases p <;> simp_all
  have hc := (Walk.cons_isPath_iff ca p).mpr ⟨path,oc⟩
  have hb := (Walk.cons_isPath_iff bc (p.cons ca)).mpr ⟨hc,by simp [bc.ne,ob]⟩
  refine ⟨p.cons xa,((p.cons ca).cons bc).cons xb,(Walk.cons_isPath_iff ..).mpr ⟨path,ox⟩,
    (Walk.cons_isPath_iff ..).mpr ⟨hb,by simp [xb.ne,xc,ox]⟩,?_,Or.inr rfl⟩
  simp; omega

/-- If a corner next to x can reach y avoiding both opposite corners x,c,
the last visited neighbor on that route gives a two-edge detour. -/
theorem hasTwoRootPaths_of_root_square {x y a b c : V} (ab : a ≠ b) (xc : x ≠ c)
    (ay : a ≠ y) (by' : b ≠ y) (xy : x ≠ y) (cy : c ≠ y)
    (xa : G.Adj x a) (xb : G.Adj x b) (bc : G.Adj b c) (ca : G.Adj c a)
    (route : (G.induce {v | v ≠ x ∧ v ≠ c}).Reachable
      ⟨a,xa.ne.symm,ca.ne.symm⟩ ⟨y,xy.symm,cy.symm⟩) : HasTwoRootPaths G x y := by
  classical
  let i := SimpleGraph.Embedding.induce (G := G) {v | v ≠ x ∧ v ≠ c}
  obtain ⟨w,hw⟩ := route.exists_isPath
  let p : G.Walk a y := w.map i.toHom
  have hp : p.IsPath := Walk.map_isPath_of_injective i.injective hw
  have off (v) (bad : v = x ∨ v = c) : v ∉ p.support := by
    rw [show p.support = _ from Walk.support_map ..]
    rintro h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact bad.elim z.property.1 z.property.2
  have ox := off x (Or.inl rfl)
  have oc := off c (Or.inr rfl)
  by_cases hit : b ∈ p.support
  · obtain ⟨l,r,_,hr,eq⟩ := hp.mem_support_iff_exists_append.mp hit
    rw [eq] at hp ox oc
    exact square_extension xb xa ca.symm bc.symm xc by' r hr
      (fun h ↦ ox ((Walk.mem_support_append_iff ..).mpr (Or.inr h)))
      (fun h ↦ hp.ne_of_mem_support_of_append ab l.start_mem_support h rfl)
      (fun h ↦ oc ((Walk.mem_support_append_iff ..).mpr (Or.inr h)))
  · exact square_extension xa xb bc ca xc ay p hp ox hit oc

/-- Project the complement of a two-terminal shore to a surviving terminal.
The completion edge represents every crossing from the omitted side. -/
private theorem shore_project_connected {W : Type*} (A : SimpleGraph W) (conn : A.Connected)
    (val : W → V) (adj : ∀ ⦃a b⦄, A.Adj a b → G.Adj (val a) (val b))
    {S : Set V} (x c : S) (boundary : ∀ u : S, ∀ v ∉ S, G.Adj u.val v → u = x ∨ u = c)
    {K : Set S} (onto : ∀ b : K, ∃ a, val a = b.val.val)
    (keep : ∀ a, ∀ h : val a ∈ S, (⟨val a,h⟩ : S) ∈ K)
    (r : K) (root : r.val = x ∨ r.val = c) :
    (((G.induce S) ⊔ SimpleGraph.edge x c).induce K).Connected := by
  classical
  let f (a : W) : K := if h : val a ∈ S then ⟨⟨val a,h⟩,keep a h⟩ else r
  apply connected_of_edge_projection conn f
  · intro b
    obtain ⟨a,eq⟩ := onto b
    exact ⟨a,by apply Subtype.ext; apply Subtype.ext; simp [f,eq,b.val.property]⟩
  · intro a b e
    have cross (u : K) (term : u.val = x ∨ u.val = c) :
        u = r ∨ ((G.induce S ⊔ SimpleGraph.edge x c).induce K).Adj u r := by
      by_cases eq : u.val = r.val
      · exact Or.inl (Subtype.ext eq)
      · right
        apply Or.inr
        change (SimpleGraph.edge x c).Adj u.val r.val
        rw [SimpleGraph.edge_adj]
        grind
    by_cases ha : val a ∈ S <;> by_cases hb : val b ∈ S
    · exact Or.inr (by simp only [f,dif_pos ha,dif_pos hb]; exact Or.inl (adj e))
    · simpa only [f,dif_pos ha,dif_neg hb] using
        cross ⟨⟨val a,ha⟩,keep a ha⟩ (boundary _ _ hb (adj e))
    · rcases cross ⟨⟨val b,hb⟩,keep b hb⟩ (boundary _ _ ha (adj e).symm) with eq | edge
      · exact Or.inl (by simpa only [f,dif_neg ha,dif_pos hb] using eq.symm)
      · exact Or.inr (by simpa only [f,dif_neg ha,dif_pos hb] using edge.symm)
    · simp [f,ha,hb]

theorem shore_completion_twoConnected (conn : PortTwoConnected G) {S : Set V} (x c : S)
    (xc : x ≠ c) (size : 3 ≤ Nat.card S)
    (boundary : ∀ u : S, ∀ v ∉ S, G.Adj u.val v → u = x ∨ u = c) :
    PortTwoConnected (G.induce S ⊔ SimpleGraph.edge x c) := by
  classical
  constructor
  · exact size
  · let i := SimpleGraph.induceUnivIso (G.induce S ⊔ SimpleGraph.edge x c)
    apply i.connected_iff.mp
    exact shore_project_connected G conn.connected id (fun _ _ e ↦ e) x c boundary
      (fun b ↦ ⟨b.val.val,rfl⟩) (fun _ _ ↦ Set.mem_univ _) ⟨x,Set.mem_univ _⟩ (Or.inl rfl)
  · intro z
    have lift : ∃ r : (({z} : Set S)ᶜ : Set S), r.val = x ∨ r.val = c := by
      by_cases eq : x = z
      · exact ⟨⟨c,fun h ↦ xc (eq.trans h.symm)⟩,Or.inr rfl⟩
      · exact ⟨⟨x,eq⟩,Or.inl rfl⟩
    obtain ⟨r,hr⟩ := lift
    exact shore_project_connected _ (conn.delete_connected z.val) Subtype.val
      (fun _ _ e ↦ e) x c boundary
      (fun b ↦ ⟨⟨b.val.val,fun e ↦ b.property (Subtype.ext e)⟩,rfl⟩)
      (fun a _ eq ↦ a.property (congrArg Subtype.val eq)) r hr

/-- Lift both paths from the shore, attaching the same exterior tail. -/
theorem hasTwoRootPaths_of_shore {S : Set V} {x c : S} {y : V}
    (paths : HasTwoRootPaths (G.induce S) x c) (tail : G.Walk c.val y)
    (ht : tail.IsPath) (outside : ∀ z ∈ tail.support.tail, z ∉ S) :
    HasTwoRootPaths G x.val y := by
  let i := SimpleGraph.Embedding.induce (G := G) S
  let extend (p : (G.induce S).Walk x c) := (p.map i.toHom).append tail
  have simple (p : (G.induce S).Walk x c) (hp : p.IsPath) : (extend p).IsPath := by
    rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
    refine ⟨(Walk.map_isPath_of_injective i.injective hp).support_nodup,ht.support_nodup.tail,?_⟩
    intro v hv ht'
    rw [Walk.support_map] at hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    exact outside _ ht' z.property
  obtain ⟨p,q,hp,hq,len,diff⟩ := paths
  refine ⟨extend p,extend q,simple p hp,simple q hq,?_,?_⟩ <;>
    simp only [extend,Walk.length_append,Walk.length_map] <;> omega

/-- In a graph connected after deleting x, any vertex outside the shore
can be reached from c by a path lying outside after its first step. -/
theorem shore_exterior_path {S : Set V} (x c : S) (xc : x ≠ c)
    (boundary : ∀ u : S, ∀ v ∉ S, G.Adj u.val v → u = x ∨ u = c)
    (conn : (G.induce {x.val}ᶜ).Connected) {y : V} (hy : y ∉ S) :
    ∃ p : G.Walk c.val y, p.IsPath ∧ ∀ z ∈ p.support.tail, z ∉ S := by
  classical
  let T := {v : V | v ∉ S ∨ v = c.val}
  let r : T := ⟨c.val,Or.inr rfl⟩
  let f (v : (({x.val} : Set V)ᶜ : Set V)) : T :=
    if h : v.val ∈ S then r else ⟨v.val,Or.inl h⟩
  have ct : (G.induce T).Connected := by
    apply connected_of_edge_projection conn f
    · intro v
      rcases v.property with out | eq
      · exact ⟨⟨v.val,fun eq ↦ out (eq ▸ x.property)⟩,by apply Subtype.ext; simp [f,out]⟩
      · exact ⟨⟨c.val,fun h ↦ xc (Subtype.ext h.symm)⟩,by apply Subtype.ext; simp [f,c.property,r,eq]⟩
    · intro a b adj
      have cross (a b : (({x.val} : Set V)ᶜ : Set V)) (ha : a.val ∈ S) (hb : b.val ∉ S)
          (e : G.Adj a.val b.val) : (G.induce T).Adj (f a) (f b) := by
        have h := (boundary ⟨a.val,ha⟩ _ hb e).resolve_left (fun eq ↦ a.property (congrArg Subtype.val eq))
        change G.Adj (f a).val (f b).val
        simpa [f,ha,hb,r,← congrArg Subtype.val h] using e
      by_cases ha : a.val ∈ S <;> by_cases hb : b.val ∈ S
      · simp [f,ha,hb]
      · exact Or.inr (cross a b ha hb adj)
      · exact Or.inr (cross b a hb ha adj.symm).symm
      · right; change G.Adj (f a).val (f b).val; simpa [f,ha,hb] using (show G.Adj a.val b.val from adj)
  obtain ⟨q,hq⟩ := ct.exists_isPath r ⟨y,Or.inl hy⟩
  let i := SimpleGraph.Embedding.induce (G := G) T
  let p : G.Walk c.val y := q.map i.toHom
  have hp : p.IsPath := Walk.map_isPath_of_injective i.injective hq
  refine ⟨p,hp,?_⟩
  have nd := hp.support_nodup
  rw [p.support_eq_cons,List.nodup_cons] at nd
  intro z hz
  have mem : z ∈ p.support := List.tail_subset _ hz
  rw [show p.support = _ from Walk.support_map ..] at mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact a.property.resolve_right (fun eq ↦ nd.1 (show c.val ∈ p.support.tail by simpa only [← eq] using hz))

/-- Each vertex left after deleting x and c can still reach the other root. -/
def RootDeletionReach (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ c, c ≠ x → ∀ cy : c ≠ y, ∀ xy : x ≠ y, ∀ a : {v : V // v ≠ x ∧ v ≠ c},
    (G.induce {v | v ≠ x ∧ v ≠ c}).Reachable a ⟨y,xy.symm,cy.symm⟩

private theorem paths_of_failed_root_deletion [Fintype V] [DecidableRel G.Adj]
    {x y : V} (conn : PortTwoConnected G) (deg : ∀ v, v ≠ x → v ≠ y → 3 ≤ G.degree v)
    (fail : ¬ RootDeletionReach G x y)
    (smaller : ∀ (S : Set V) [Fintype S], Nat.card S < Nat.card V →
      ∀ (A : SimpleGraph S) [DecidableRel A.Adj] (u v : S), PortTwoConnected A →
        A.Adj u v → (∀ z, z ≠ u → z ≠ v → 3 ≤ A.degree z) → HasTwoRootPaths A u v) :
    HasTwoRootPaths G x y := by
  classical
  unfold RootDeletionReach at fail
  push_neg at fail
  obtain ⟨c,cx,cy,xy,a,no⟩ := fail
  let T := {v : V | v ≠ x ∧ v ≠ c}
  let S := {v : V | v = x ∨ v = c ∨ ∃ h : v ∈ T, (G.induce T).Reachable a ⟨v,h⟩}
  let u : S := ⟨x,Or.inl rfl⟩
  let v : S := ⟨c,Or.inr (Or.inl rfl)⟩
  have uv : u ≠ v := fun eq ↦ cx (congrArg Subtype.val eq).symm
  have out : y ∉ S := by
    rintro (eq | eq | ⟨_,r⟩)
    · exact xy eq.symm
    · exact cy eq.symm
    · exact no r
  have boundary (z : S) (b : V) (hb : b ∉ S) (e : G.Adj z.val b) : z = u ∨ z = v := by
    rcases z.property with eq | eq | ⟨h,r⟩
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr (Subtype.ext eq)
    · exfalso
      have bt : b ∈ T := ⟨fun eq ↦ hb (Or.inl eq),fun eq ↦ hb (Or.inr (Or.inl eq))⟩
      exact hb (Or.inr (Or.inr ⟨bt,r.trans ((show (G.induce T).Adj ⟨z.val,h⟩ ⟨b,bt⟩ from e).reachable)⟩))
  let z : S := ⟨a.val,Or.inr (Or.inr ⟨a.property,.rfl⟩)⟩
  have size : 3 ≤ Nat.card S := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.two_lt_card_iff.mpr ⟨u,v,z,uv,
      fun eq ↦ a.property.1 (congrArg Subtype.val eq).symm,
      fun eq ↦ a.property.2 (congrArg Subtype.val eq).symm⟩
  have lt : Nat.card S < Nat.card V := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt out
  let A := G.induce S ⊔ SimpleGraph.edge u v
  have ac := shore_completion_twoConnected conn u v uv size boundary
  have adj : A.Adj u v := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,uv⟩)
  have ad (w : S) (hu : w ≠ u) (hv : w ≠ v) : 3 ≤ A.degree w := by
    have sub : G.neighborSet w.val ⊆ S := by
      intro b e
      by_contra hb
      exact (boundary w b hb e).elim hu hv
    have orig := G.degree_induce_of_neighborSet_subset (s := S) sub
    exact (orig.symm ▸ deg _ (fun eq ↦ hu (Subtype.ext eq)) (fun eq ↦ out (eq ▸ w.property))).trans
      ((G.induce S).degree_le_of_le (v := w) (show G.induce S ≤ A from le_sup_left))
  have paths := hasTwoRootPaths_of_completion (smaller S lt A u v ac adj ad)
  obtain ⟨p,hp,off⟩ := shore_exterior_path u v uv boundary (conn.delete_connected x) out
  exact hasTwoRootPaths_of_shore paths p hp off

/-- Induction hypothesis on the vertex count for a completed root edge. -/
def SmallerRootedPaths (n : ℕ) : Prop :=
  ∀ (U : Type w) [Fintype U], Nat.card U < n →
    ∀ (A : SimpleGraph U) [DecidableRel A.Adj] (u v : U), PortTwoConnected A →
      A.Adj u v → (∀ z, z ≠ u → z ≠ v → 3 ≤ A.degree z) → HasTwoRootPaths A u v

theorem finiteRootedTwoPathTarget_of_root_deletions_induction
    (core : ∀ (U : Type w) [Fintype U] (A : SimpleGraph U) [DecidableRel A.Adj],
      PortTwoConnected A → (∀ v, 3 ≤ A.degree v) → ∀ x y, A.Adj x y →
      RootDeletionReach A x y → RootDeletionReach A y x → SmallerRootedPaths.{w} (Nat.card U) → HasTwoRootPaths A x y) :
    FiniteRootedTwoPathTarget.{w} := by
  classical
  have solve (n : ℕ) : ∀ (U : Type w) [Fintype U], Nat.card U = n →
      ∀ (A : SimpleGraph U) [DecidableRel A.Adj] (x y : U), PortTwoConnected A →
        A.Adj x y → (∀ v, v ≠ x → v ≠ y → 3 ≤ A.degree v) → HasTwoRootPaths A x y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U _ size A _ x y conn xy deg
      have smaller (r : U) := card_off_root r
      have less (r : U) : Nat.card {v : U // v ≠ r} < n := by
        have s := conn.size
        rw [Nat.card_eq_fintype_card] at s size
        rw [smaller]
        omega
      by_cases small : A.degree x < 3
      · exact suppress_low_root conn xy small deg (ih _ (less x) _ rfl)
      by_cases other : A.degree y < 3
      · exact (suppress_low_root conn xy.symm other (fun v hy hx ↦ deg v hx hy)
          (ih _ (less y) _ rfl)).symm
      have allDeg (v) : 3 ≤ A.degree v := by
        by_cases hx : v = x
        · exact hx ▸ Nat.le_of_not_lt small
        by_cases hy : v = y
        · exact hy ▸ Nat.le_of_not_lt other
        exact deg v hx hy
      have descend (S : Set U) [Fintype S] (lt : Nat.card S < Nat.card U) :=
        ih _ (lt.trans_eq size) S rfl
      by_cases reach : RootDeletionReach A x y
      · by_cases back : RootDeletionReach A y x
        · exact core U A conn allDeg x y xy reach back (fun W _ h ↦ ih _ (h.trans_eq size) W rfl)
        · exact (paths_of_failed_root_deletion conn (fun v hy hx ↦ deg v hx hy) back descend).symm
      · exact paths_of_failed_root_deletion conn deg reach descend
  intro U _ A _ x y xy size conn del deg
  let C := A ⊔ SimpleGraph.edge x y
  apply hasTwoRootPaths_of_completion
  exact solve _ U rfl C x y ⟨size,conn,del⟩
    (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,xy⟩))
    (fun v hx hy ↦ (deg v hx hy).trans (A.degree_le_of_le (v := v) (show A ≤ C from le_sup_left)))

theorem finiteRootedTwoPathTarget_of_root_deletions
    (core : ∀ (U : Type w) [Fintype U] (A : SimpleGraph U) [DecidableRel A.Adj],
      PortTwoConnected A → (∀ v, 3 ≤ A.degree v) → ∀ x y, A.Adj x y →
      RootDeletionReach A x y → RootDeletionReach A y x → HasTwoRootPaths A x y) :
    FiniteRootedTwoPathTarget.{w} :=
  finiteRootedTwoPathTarget_of_root_deletions_induction
    (fun U _ A _ conn deg x y xy rx ry _ ↦ core U A conn deg x y xy rx ry)

theorem finiteRootedTwoPathTarget_of_min_degree_edges (core : FiniteEdgeTwoPathTarget.{w}) :
    FiniteRootedTwoPathTarget.{w} :=
  finiteRootedTwoPathTarget_of_root_deletions (fun U _ A _ conn deg x y xy _ _ ↦ core U A conn deg x y xy)

/-- With y excluded, a vertex other than x has at most one neighbor in N(x). -/
def NoRootSquare (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ c, c ≠ x → c ≠ y → ∀ a b, a ≠ y → b ≠ y →
    G.Adj x a → G.Adj x b → G.Adj c a → G.Adj c b → a = b

theorem path_or_sparse_root {x y : V} (conn : PortTwoConnected G) (xy : x ≠ y)
    (reach : RootDeletionReach G x y) :
    HasTwoRootPaths G x y ∨ IndependentRootNeighbors G x y ∧ NoRootSquare G x y := by
  classical
  by_cases tri : IndependentRootNeighbors G x y
  · by_cases sq : NoRootSquare G x y
    · exact Or.inr ⟨tri,sq⟩
    · unfold NoRootSquare at sq
      push_neg at sq
      obtain ⟨c,cx,cy,a,b,ay,by',xa,xb,ca,cb,ab⟩ := sq
      exact Or.inl (hasTwoRootPaths_of_root_square ab cx.symm ay by' xy cy xa xb cb.symm ca
        (reach c cx cy xy ⟨a,xa.ne.symm,ca.ne.symm⟩))
  · unfold IndependentRootNeighbors at tri
    push_neg at tri
    obtain ⟨a,b,ay,by',xa,xb,ab⟩ := tri
    exact Or.inl (hasTwoRootPaths_of_root_triangle conn xy ay by' xa xb ab)

/-- The residual problem for the neighborhood contraction: after omitting
the opposite terminal, neither terminal lies on a triangle or square. -/
theorem finiteRootedTwoPathTarget_of_no_root_short_cycles
    (core : ∀ (U : Type w) [Fintype U] (A : SimpleGraph U) [DecidableRel A.Adj],
      PortTwoConnected A → (∀ v, 3 ≤ A.degree v) → ∀ x y, A.Adj x y →
      RootDeletionReach A x y → RootDeletionReach A y x →
      IndependentRootNeighbors A x y → NoRootSquare A x y →
      IndependentRootNeighbors A y x → NoRootSquare A y x → HasTwoRootPaths A x y) :
    FiniteRootedTwoPathTarget.{w} := by
  apply finiteRootedTwoPathTarget_of_root_deletions
  intro U _ A _ conn deg x y xy reach back
  rcases path_or_sparse_root conn xy.ne reach with paths | ⟨tx,sx⟩
  · exact paths
  rcases path_or_sparse_root conn xy.ne.symm back with paths | ⟨ty,sy⟩
  · exact paths.symm
  exact core U A conn deg x y xy reach back tx sx ty sy

end Erdos64.ExpanderExactCycles
