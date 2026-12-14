import Erdos64.ExpanderEscapeArcs
import Mathlib.Topology.Sequences
import Mathlib.Topology.Bases

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped BigOperators Classical

/-- A uniform upper bound on the number of vertices in a radius-`r` ball. -/
def rootedBallBound (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + D * rootedBallBound D r

private noncomputable def ballFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (o : V) (r : ℕ) : Finset V :=
  univ.filter (· ∈ rootedBall G o r)

private theorem mem_ballFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {o x : V} {r : ℕ} :
    x ∈ ballFinset G o r ↔ G.edist o x ≤ (r : ENat) := by
  simp [ballFinset, rootedBall]

private theorem card_ballFinset_le {V : Type*} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (cap : ∀ x, G.degree x ≤ D) (o : V) (r : ℕ) :
    (ballFinset G o r).card ≤ rootedBallBound D r := by
  classical
  induction r generalizing o with
  | zero =>
    have eq : ballFinset G o 0 = {o} := by
      ext x
      simp only [mem_ballFinset, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
        mem_singleton]
      exact eq_comm
    simp [eq, rootedBallBound]
  | succ r ih =>
    have sub : ballFinset G o (r + 1) ⊆
        insert o ((G.neighborFinset o).biUnion (fun v ↦ ballFinset G v r)) := by
      intro x hx
      have h := mem_ballFinset.mp hx
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.coe_ne_top _) h)
      have len : p.length ≤ r + 1 := by exact_mod_cast hp.trans_le h
      cases p with
      | nil => exact mem_insert_self _ _
      | cons adj rest =>
        refine mem_insert_of_mem (mem_biUnion.mpr ⟨_, (G.mem_neighborFinset o _).mpr adj, ?_⟩)
        have tail : rest.length ≤ r := by simpa using len
        exact mem_ballFinset.mpr (rest.edist_le.trans (by exact_mod_cast tail))
    calc
      _ ≤ (insert o ((G.neighborFinset o).biUnion fun v ↦ ballFinset G v r)).card :=
        card_le_card sub
      _ ≤ _ := by
        have hu := card_biUnion_le_card_mul (G.neighborFinset o)
          (fun v ↦ ballFinset G v r) (rootedBallBound D r) (fun v _ ↦ ih v)
        have hd := Nat.mul_le_mul_right (rootedBallBound D r)
          (by simpa using cap o : (G.neighborFinset o).card ≤ D)
        have hInsert := card_insert_le o ((G.neighborFinset o).biUnion fun v ↦ ballFinset G v r)
        rw [rootedBallBound]
        omega

/-- Every rooted ball in a finite graph of maximum degree `D` has uniformly
bounded order, including when the graph is disconnected. -/
theorem card_rootedBall_le {V : Type*} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (cap : ∀ x, G.degree x ≤ D) (o : V) (r : ℕ) :
    letI := Fintype.ofFinite (rootedBall G o r)
    Fintype.card (rootedBall G o r) ≤ rootedBallBound D r := by
  letI := Fintype.ofFinite (rootedBall G o r)
  let e : rootedBall G o r ≃ ↥(ballFinset G o r) :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_ballFinset.symm)
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact card_ballFinset_le G cap o r

/-- Labelled representatives of rooted graphs of order at most `B`. -/
abbrev RootedGraphModel (B : ℕ) :=
  Σ n : Fin (B + 1), SimpleGraph (Fin n.val) × Fin n.val

/-- An isomorphism of graphs taking the first specified root to the second. -/
def RootedGraphIso {V W : Type*} (G : SimpleGraph V) (o : V) (H : SimpleGraph W) (p : W) :
    Prop :=
  ∃ e : G ≃g H, e o = p

private def rootedModelSetoid (B : ℕ) : Setoid (RootedGraphModel B) where
  r a b := RootedGraphIso a.2.1 a.2.2 b.2.1 b.2.2
  iseqv := ⟨fun _ ↦ ⟨Iso.refl, rfl⟩,
    fun ⟨e, h⟩ ↦ ⟨e.symm, by rw [← h]; exact RelIso.symm_apply_apply e _⟩,
    fun ⟨e, h⟩ ⟨f, j⟩ ↦ ⟨f.comp e, by change f (e _) = _; rw [h, j]⟩⟩

/-- The finite space of rooted graph isomorphism types of order at most `B`. -/
def RootedGraphType (B : ℕ) := Quotient (rootedModelSetoid B)

instance (B : ℕ) : Finite (RootedGraphType B) :=
  inferInstanceAs (Finite (Quotient (rootedModelSetoid B)))

noncomputable instance (B : ℕ) : Fintype (RootedGraphType B) := Fintype.ofFinite _

private noncomputable def labelRootedGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (o : V) {B : ℕ} (size : Fintype.card V ≤ B) : RootedGraphModel B :=
  let e := Fintype.equivFin V
  ⟨⟨Fintype.card V, Nat.lt_succ_of_le size⟩, G.comap e.symm, e o⟩

private theorem labelRootedGraph_iso {V : Type*} [Fintype V] (G : SimpleGraph V)
    (o : V) {B : ℕ} (size : Fintype.card V ≤ B) :
    RootedGraphIso G o (labelRootedGraph G o size).2.1 (labelRootedGraph G o size).2.2 :=
  ⟨(Iso.comap (Fintype.equivFin V).symm G).symm, rfl⟩

private theorem labelRootedGraph_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {o : V} {p : W} {B : ℕ}
    (hg : Fintype.card V ≤ B) (hh : Fintype.card W ≤ B) (iso : RootedGraphIso G o H p) :
    (Quotient.mk (rootedModelSetoid B) (labelRootedGraph G o hg) : RootedGraphType B) =
      Quotient.mk (rootedModelSetoid B) (labelRootedGraph H p hh) := by
  obtain ⟨g, go⟩ := labelRootedGraph_iso G o hg
  obtain ⟨h, ho⟩ := labelRootedGraph_iso H p hh
  obtain ⟨e, he⟩ := iso
  apply Quotient.sound
  change RootedGraphIso _ _ _ _
  refine ⟨h.comp (e.comp g.symm), ?_⟩
  change h (e (g.symm _)) = _
  rw [← go, RelIso.symm_apply_apply, he, ho]

private noncomputable def rootedBallModel {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) (o : V) (r : ℕ) :
    RootedGraphModel (rootedBallBound D r) := by
  letI := Fintype.ofFinite (rootedBall G o r)
  exact labelRootedGraph (G.induce (rootedBall G o r)) ⟨o, by simp [rootedBall]⟩
    (card_rootedBall_le G cap o r)

private theorem rootedBallModel_iso {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) (o : V) (r : ℕ) :
    RootedGraphIso (G.induce (rootedBall G o r)) ⟨o, by simp [rootedBall]⟩
      (rootedBallModel G cap o r).2.1 (rootedBallModel G cap o r).2.2 := by
  letI := Fintype.ofFinite (rootedBall G o r)
  exact labelRootedGraph_iso _ _ _

/-- The isomorphism type of the induced radius-`r` ball with its root marked. -/
noncomputable def rootedBallType {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) (o : V) (r : ℕ) :
    RootedGraphType (rootedBallBound D r) :=
  Quotient.mk _ (rootedBallModel G cap o r)

/-- The finite code identifies exactly the rooted isomorphism classes of balls. -/
theorem rootedBallType_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {D : ℕ}
    (capG : ∀ x, G.degree x ≤ D) (capH : ∀ x, H.degree x ≤ D) (o : V) (p : W) (r : ℕ) :
    rootedBallType G capG o r = rootedBallType H capH p r ↔
      RootedGraphIso (G.induce (rootedBall G o r)) ⟨o, by simp [rootedBall]⟩
        (H.induce (rootedBall H p r)) ⟨p, by simp [rootedBall]⟩ := by
  obtain ⟨g, hg⟩ := rootedBallModel_iso G capG o r
  obtain ⟨h, hh⟩ := rootedBallModel_iso H capH p r
  constructor
  · intro eq
    have iso := Quotient.exact eq
    obtain ⟨e, he⟩ : RootedGraphIso _ _ _ _ := iso
    refine ⟨h.symm.comp (e.comp g), ?_⟩
    change h.symm (e (g _)) = _
    rw [hg, he, ← hh]
    exact RelIso.symm_apply_apply h _
  · rintro ⟨e, he⟩
    apply Quotient.sound
    change RootedGraphIso _ _ _ _
    refine ⟨h.comp (e.comp g.symm), ?_⟩
    change h (e (g.symm _)) = _
    rw [← hg, RelIso.symm_apply_apply, he, hh]

/-- The uniform-root law assigns to a type the fraction of vertices with that ball. -/
noncomputable def uniformRootBallMass {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) (r : ℕ)
    (a : RootedGraphType (rootedBallBound D r)) : ℝ :=
  ∑ o : V, if rootedBallType G cap o r = a then (Fintype.card V : ℝ)⁻¹ else 0

theorem uniformRootBallMass_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) (r : ℕ)
    (a : RootedGraphType (rootedBallBound D r)) : 0 ≤ uniformRootBallMass G cap r a :=
  sum_nonneg (fun _ _ ↦ by split <;> positivity)

theorem sum_uniformRootBallMass {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) (r : ℕ) :
    ∑ a, uniformRootBallMass G cap r a = 1 := by
  simp only [uniformRootBallMass, sum_comm (s := (univ : Finset (RootedGraphType _))),
    sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

private theorem edist_le_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (u v : V) : H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases top : G.edist u v = ⊤
  · rw [top]; exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top top
    simpa only [Walk.length_map, hp] using (p.map f).edist_le

private theorem edist_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v) = G.edist u v := by
  apply le_antisymm (edist_le_of_hom e.toHom u v)
  simpa only [RelIso.symm_apply_apply, RelIso.coe_toRelEmbedding, RelEmbedding.coe_toRelHom]
    using edist_le_of_hom e.symm.toHom (e u) (e v)

private def rootedBallIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o : V} {p : W} (e : G ≃g H) (root : e o = p) (s : ℕ) :
    G.induce (rootedBall G o s) ≃g H.induce (rootedBall H p s) := by
  have mem (x : V) : e x ∈ rootedBall H p s ↔ x ∈ rootedBall G o s := by
    change H.edist p (e x) ≤ (s : ENat) ↔ G.edist o x ≤ (s : ENat)
    rw [← root, edist_eq_of_iso e]
  exact ⟨e.toEquiv.subtypeEquiv (fun x ↦ (mem x).symm), fun {_ _} ↦ e.map_adj_iff⟩

private theorem rootedBallIsoOfIso_root {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o : V} {p : W} (e : G ≃g H) (root : e o = p) (s : ℕ) :
    rootedBallIsoOfIso e root s ⟨o, by simp [rootedBall]⟩ = ⟨p, by simp [rootedBall]⟩ :=
  Subtype.ext root

private theorem rootedBall_nested {V : Type*} (G : SimpleGraph V) (o : V)
    {s r : ℕ} (hs : s ≤ r) :
    RootedGraphIso
      ((G.induce (rootedBall G o r)).induce
        (rootedBall (G.induce (rootedBall G o r)) ⟨o, by simp [rootedBall]⟩ s))
      ⟨⟨o, by simp [rootedBall]⟩, by simp [rootedBall]⟩
      (G.induce (rootedBall G o s)) ⟨o, by simp [rootedBall]⟩ := by
  let A := rootedBall G o r
  let F := G.induce A
  let a : A := ⟨o, by simp [A, rootedBall]⟩
  have mem (x : A) : x ∈ rootedBall F a s ↔ (x : V) ∈ rootedBall G o s := by
    change F.edist a x ≤ (s : ENat) ↔ G.edist o x ≤ (s : ENat)
    rw [rootedBall_edist G o r x]
  let e : rootedBall F a s ≃ rootedBall G o s :=
    { toFun := fun x ↦ ⟨x.val.val, (mem x.val).mp x.property⟩
      invFun := fun x ↦
        have hx : x.val ∈ A := x.property.trans (by exact_mod_cast hs : (s : ENat) ≤ r)
        ⟨⟨x.val, hx⟩, (mem ⟨x.val, hx⟩).mpr x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨⟨e, fun {_ _} ↦ Iff.rfl⟩, rfl⟩

private noncomputable def truncateModel {B : ℕ} (D s : ℕ) (a : RootedGraphModel B) :
    RootedGraphType (rootedBallBound D s) := by
  let A := rootedBall a.2.1 a.2.2 s
  letI := Fintype.ofFinite A
  exact if size : Fintype.card A ≤ rootedBallBound D s then
    Quotient.mk _ (labelRootedGraph (a.2.1.induce A) ⟨a.2.2, by simp [A, rootedBall]⟩ size)
  else Quotient.mk _ ⟨⟨1, Nat.lt_succ_of_le (by cases s <;> simp [rootedBallBound])⟩, ⊥, 0⟩

/-- Truncate a rooted graph type to its induced ball of radius `s`. The singleton
fallback is only used on codes whose truncated order exceeds the degree-bound
budget; it is never used for roots in graphs of maximum degree at most `D`. -/
noncomputable def truncateRootedBallType {D r : ℕ} (s : ℕ) :
    RootedGraphType (rootedBallBound D r) → RootedGraphType (rootedBallBound D s) :=
  Quotient.lift (truncateModel D s) (by
    intro a b hab
    obtain ⟨e, he⟩ : RootedGraphIso _ _ _ _ := hab
    let f := rootedBallIsoOfIso e he s
    letI := Fintype.ofFinite (rootedBall a.2.1 a.2.2 s)
    letI := Fintype.ofFinite (rootedBall b.2.1 b.2.2 s)
    have card := Fintype.card_congr f.toEquiv
    unfold truncateModel
    dsimp only
    by_cases ha : Fintype.card (rootedBall a.2.1 a.2.2 s) ≤ rootedBallBound D s
    · have hb : Fintype.card (rootedBall b.2.1 b.2.2 s) ≤ rootedBallBound D s :=
        card.symm ▸ ha
      rw [dif_pos ha, dif_pos hb]
      exact labelRootedGraph_eq_of_iso ha hb ⟨f, rootedBallIsoOfIso_root e he s⟩
    · have hb : ¬ Fintype.card (rootedBall b.2.1 b.2.2 s) ≤ rootedBallBound D s :=
        fun h ↦ ha (card ▸ h)
      rw [dif_neg ha, dif_neg hb])

/-- On an actual radius-`r` ball, truncation retrieves the radius-`s` ball of
the original graph, including its marked root. -/
theorem truncate_rootedBallType {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) (o : V) {s r : ℕ} (hs : s ≤ r) :
    truncateRootedBallType (D := D) (r := r) s (rootedBallType G cap o r) =
      rootedBallType G cap o s := by
  obtain ⟨e, root⟩ := rootedBallModel_iso G cap o r
  obtain ⟨nest, hn⟩ := rootedBall_nested G o hs
  let f := rootedBallIsoOfIso e root s
  let g := nest.comp f.symm
  letI := Fintype.ofFinite (rootedBall G o s)
  letI := Fintype.ofFinite (rootedBall (rootedBallModel G cap o r).2.1
    (rootedBallModel G cap o r).2.2 s)
  have hg := Fintype.card_congr g.toEquiv
  have size := hg.trans_le (card_rootedBall_le G cap o s)
  change truncateModel D s (rootedBallModel G cap o r) = _
  unfold truncateModel
  dsimp only
  rw [dif_pos size]
  exact labelRootedGraph_eq_of_iso size (card_rootedBall_le G cap o s) ⟨g, by
    change nest (f.symm _) = _
    rw [← rootedBallIsoOfIso_root e root s, RelIso.symm_apply_apply, hn]⟩

/-- The smaller-ball law is the pushforward of the larger-ball law under truncation. -/
theorem uniformRootBallMass_truncate {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ x, G.degree x ≤ D) {s r : ℕ} (hs : s ≤ r)
    (a : RootedGraphType (rootedBallBound D s)) :
    uniformRootBallMass G cap s a =
      ∑ b ∈ univ.filter (fun b ↦ truncateRootedBallType (D := D) (r := r) s b = a),
        uniformRootBallMass G cap r b := by
  classical
  let fibers := univ.filter (fun b ↦ truncateRootedBallType (D := D) (r := r) s b = a)
  change _ = ∑ b ∈ fibers, uniformRootBallMass G cap r b
  unfold uniformRootBallMass
  rw [sum_comm (s := fibers)]
  apply sum_congr rfl
  intro o _
  rw [sum_ite_eq]
  simp only [show rootedBallType G cap o r ∈ fibers ↔ rootedBallType G cap o s = a by
    simp [fibers, truncate_rootedBallType G cap o hs]]

/-- For any subsequence along which all uniform-root ball probabilities converge,
the limiting laws at every pair of radii agree under truncation. -/
theorem uniformRootBallMass_limit_compatible {W : ℕ → Type*} [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)) {D : ℕ} (cap : ∀ i x, (H i).degree x ≤ D)
    (f : ℕ → ℕ) (p : ∀ r, RootedGraphType (rootedBallBound D r) → ℝ)
    (lim : ∀ r a, Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a)
      atTop (𝓝 (p r a))) {s r : ℕ} (hs : s ≤ r) (a : RootedGraphType (rootedBallBound D s)) :
    p s a = ∑ b ∈ univ.filter (fun b ↦ truncateRootedBallType (D := D) (r := r) s b = a), p r b := by
  have sums := tendsto_finset_sum
    (univ.filter (fun b ↦ truncateRootedBallType (D := D) (r := r) s b = a))
    (fun b _ ↦ lim r b)
  have eq := funext (fun i ↦ uniformRootBallMass_truncate (H (f i)) (cap (f i)) hs a)
  rw [← eq] at sums
  exact tendsto_nhds_unique (lim s a) sums

/-- There is one strictly increasing subsequence along which the ball laws
converge at every radius and every rooted isomorphism type. Each limiting
finite-dimensional marginal has nonnegative coordinates and total mass one. -/
theorem exists_uniformRootBallMass_subseq {W : ℕ → Type*} [∀ i, Fintype (W i)]
    [∀ i, Nonempty (W i)] (H : ∀ i, SimpleGraph (W i)) {D : ℕ}
    (cap : ∀ i x, (H i).degree x ≤ D) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : ∀ r, RootedGraphType (rootedBallBound D r) → ℝ,
        (∀ r a, 0 ≤ p r a) ∧ (∀ r, ∑ a, p r a = 1) ∧
        ∀ r a, Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a)
          atTop (𝓝 (p r a)) := by
  let X := ∀ r : ℕ, RootedGraphType (rootedBallBound D r) → Set.Icc (0 : ℝ) 1
  letI : CompactSpace X := inferInstanceAs (CompactSpace (∀ r : ℕ,
    RootedGraphType (rootedBallBound D r) → Set.Icc (0 : ℝ) 1))
  letI : FirstCountableTopology X := inferInstanceAs (FirstCountableTopology (∀ r : ℕ,
    RootedGraphType (rootedBallBound D r) → Set.Icc (0 : ℝ) 1))
  let mass (i : ℕ) : X := fun r a ↦ ⟨uniformRootBallMass (H i) (cap i) r a,
    uniformRootBallMass_nonneg (H i) (cap i) r a, by
      rw [← sum_uniformRootBallMass (H i) (cap i) r]
      exact single_le_sum (fun b _ ↦ uniformRootBallMass_nonneg (H i) (cap i) r b)
        (mem_univ a)⟩
  obtain ⟨p, f, mono, lim⟩ := SeqCompactSpace.tendsto_subseq mass
  have coord (r : ℕ) (a : RootedGraphType (rootedBallBound D r)) :
      Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
        (𝓝 (p r a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp lim r) a)
  refine ⟨f, mono, fun r a ↦ p r a, fun r a ↦ (p r a).property.1, ?_, coord⟩
  intro r
  have limSum := tendsto_finset_sum univ (fun a _ ↦ coord r a)
  have sums : (fun i ↦ ∑ a, uniformRootBallMass (H (f i)) (cap (f i)) r a) =
      fun _ ↦ (1 : ℝ) := funext (fun i ↦ sum_uniformRootBallMass (H (f i)) (cap (f i)) r)
  rw [sums] at limSum
  exact tendsto_nhds_unique limSum tendsto_const_nhds

/-- The common subsequence of uniform-root laws has compatible probability marginals. -/
theorem exists_compatible_uniformRootBallMass_subseq {W : ℕ → Type*} [∀ i, Fintype (W i)]
    [∀ i, Nonempty (W i)] (H : ∀ i, SimpleGraph (W i)) {D : ℕ}
    (cap : ∀ i x, (H i).degree x ≤ D) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : ∀ r, RootedGraphType (rootedBallBound D r) → ℝ,
        (∀ r a, 0 ≤ p r a) ∧ (∀ r, ∑ a, p r a = 1) ∧
        (∀ r a, Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a)
          atTop (𝓝 (p r a))) ∧
        ∀ s r, s ≤ r → ∀ a,
          p s a = ∑ b ∈ univ.filter (fun b ↦ truncateRootedBallType (D := D) (r := r) s b = a),
            p r b := by
  obtain ⟨f, mono, p, nonneg, total, lim⟩ := exists_uniformRootBallMass_subseq H cap
  exact ⟨f, mono, p, nonneg, total, lim,
    fun _ _ hs a ↦ uniformRootBallMass_limit_compatible H cap f p lim hs a⟩

end Erdos64.ExpanderExactCycles
