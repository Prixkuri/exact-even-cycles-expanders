import Erdos64.ExpanderRootedBallLaws
import Mathlib.Order.DirectedInverseSystem

namespace Erdos64.ExpanderExactCycles

open SimpleGraph
open scoped Classical

section

variable {V : ℕ → Type} (G : ∀ n, SimpleGraph (V n)) (root : ∀ n, V n)
  (step : ∀ n, G n ↪g G (n + 1))

private abbrev ballChainMap {i j : ℕ} (h : i ≤ j) (x : V i) : V j :=
  Nat.leRecOn h (fun {n} ↦ step n) x

private theorem chain_adj {i j : ℕ} (h : i ≤ j) (x y : V i) :
    (G j).Adj (ballChainMap G step h x) (ballChainMap G step h y) ↔ (G i).Adj x y := by
  induction h with
  | refl => simp only [ballChainMap, Nat.leRecOn_self]
  | step h ih => simpa only [Nat.leRecOn_succ h, (step _).map_adj_iff] using ih

private theorem chain_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (ballChainMap G step h) := by
  induction h with
  | refl => intro x y eq; simpa only [ballChainMap, Nat.leRecOn_self] using eq
  | step h ih =>
    intro x y eq
    simp only [Nat.leRecOn_succ h] at eq
    exact ih ((step _).toEmbedding.injective eq)

private abbrev ballChainEmb (i j : ℕ) (h : i ≤ j) : V i ↪ V j :=
  ⟨ballChainMap G step h, chain_injective G step i j h⟩

private instance : DirectedSystem V (fun i j h ↦ ballChainEmb G step i j h) where
  map_self := by intros; exact Nat.leRecOn_self _
  map_map := by
    intro k j i hij hjk x
    change ballChainMap G step hjk (ballChainMap G step hij x) =
      ballChainMap G step (hij.trans hjk) x
    induction hjk with
    | refl => simp only [ballChainMap, Nat.leRecOn_self]
    | step h ih => simp only [Nat.leRecOn_succ h, Nat.leRecOn_succ (hij.trans h), ih]

private abbrev BallChainVertices := DirectLimit V (ballChainEmb G step)

private def ballChainVertex (n : ℕ) (x : V n) : BallChainVertices G step :=
  ⟦⟨n, x⟩⟧

private noncomputable def chainAdj :
    BallChainVertices G step → BallChainVertices G step → Prop :=
  DirectLimit.lift₂ (ballChainEmb G step) (ballChainEmb G step)
    (fun i ↦ (G i).Adj) (fun _ _ h x y ↦ propext (chain_adj G step h x y).symm)

private theorem chainAdj_stage (n : ℕ) (x y : V n) :
    chainAdj G step (ballChainVertex G step n x) (ballChainVertex G step n y) = (G n).Adj x y :=
  DirectLimit.lift₂_def _ _ _ _ _ _ _

private noncomputable def ballChainGraph : SimpleGraph (BallChainVertices G step) where
  Adj := chainAdj G step
  symm := by
    apply DirectLimit.induction₂
    intro i x y
    change chainAdj G step (ballChainVertex G step i x) (ballChainVertex G step i y) →
      chainAdj G step (ballChainVertex G step i y) (ballChainVertex G step i x)
    rw [chainAdj_stage, chainAdj_stage]
    exact fun edge ↦ (G i).symm edge
  loopless := by
    apply DirectLimit.induction
    intro i x
    change ¬ chainAdj G step (ballChainVertex G step i x) (ballChainVertex G step i x)
    rw [chainAdj_stage]
    exact (G i).loopless x

private noncomputable def ballChainEmbedding (n : ℕ) :
    G n ↪g ballChainGraph G step where
  toFun := ballChainVertex G step n
  inj' := DirectLimit.mk_injective _ (chain_injective G step) n
  map_rel_iff' := by
    intro x y
    change chainAdj G step (ballChainVertex G step n x) (ballChainVertex G step n y) ↔ _
    rw [chainAdj_stage]

variable (rootStep : ∀ n, step n (root n) = root (n + 1))

include rootStep in
private theorem chain_root {i j : ℕ} (h : i ≤ j) :
    ballChainMap G step h (root i) = root j := by
  induction h with
  | refl => exact Nat.leRecOn_self _
  | step h ih => rw [ballChainMap, Nat.leRecOn_succ h, ← ballChainMap, ih, rootStep]

include rootStep in
private theorem chain_root_eq (n : ℕ) :
    ballChainVertex G step 0 (root 0) = ballChainVertex G step n (root n) := by
  exact Quotient.sound ⟨n, Nat.zero_le n, le_rfl, by
    change ballChainMap G step (Nat.zero_le n) (root 0) = ballChainMap G step le_rfl (root n)
    rw [chain_root G root step rootStep, ballChainMap, Nat.leRecOn_self]⟩

variable (distStep : ∀ n x, (G (n + 1)).edist (root (n + 1)) (step n x) =
  (G n).edist (root n) x)

include distStep in
private theorem chain_dist {i j : ℕ} (h : i ≤ j) (x : V i) :
    (G j).edist (root j) (ballChainMap G step h x) = (G i).edist (root i) x := by
  induction h with
  | refl => simp only [ballChainMap, Nat.leRecOn_self]
  | step h ih => simpa only [ballChainMap, Nat.leRecOn_succ h, distStep] using ih

private noncomputable def chainDistance : BallChainVertices G step → ENat :=
  DirectLimit.lift _ (fun n x ↦ (G n).edist (root n) x)
    (fun _ _ h x ↦ (chain_dist G root step distStep h x).symm)

private theorem chainDistance_stage (n : ℕ) (x : V n) :
    chainDistance G root step distStep (ballChainVertex G step n x) = (G n).edist (root n) x := rfl

private theorem chainDistance_adj {a b : BallChainVertices G step}
    (edge : (ballChainGraph G step).Adj a b) :
    chainDistance G root step distStep b ≤ chainDistance G root step distStep a + 1 := by
  obtain ⟨i, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ a b
  change chainAdj G step (ballChainVertex G step i x) (ballChainVertex G step i y) at edge
  rw [chainAdj_stage] at edge
  change chainDistance G root step distStep (ballChainVertex G step i y) ≤
    chainDistance G root step distStep (ballChainVertex G step i x) + 1
  rw [chainDistance_stage, chainDistance_stage]
  exact ((G i).edist_triangle (u := root i) (v := x) (w := y)).trans_eq
    (congrArg ((G i).edist (root i) x + ·) (edist_eq_one_iff_adj.mpr edge))

private theorem chainDistance_walk {a b : BallChainVertices G step}
    (p : (ballChainGraph G step).Walk a b) :
    chainDistance G root step distStep b ≤ chainDistance G root step distStep a + (p.length : ENat) := by
  induction p with
  | nil => simp
  | cons edge p ih =>
    have le := (add_le_add_right (chainDistance_adj G root step distStep edge) (p.length : ENat))
    exact ih.trans (by simpa [Walk.length_cons, Nat.cast_succ, add_assoc, add_left_comm, add_comm]
      using le)

include rootStep distStep in
private theorem chain_edist_stage (n : ℕ) (x : V n)
    (within : (G n).edist (root n) x ≤ (n : ENat)) :
    (ballChainGraph G step).edist (ballChainVertex G step 0 (root 0))
      (ballChainVertex G step n x) = (G n).edist (root n) x := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.coe_ne_top _) within)
  have upper := (p.map (ballChainEmbedding G step n).toHom).edist_le
  rw [Walk.length_map, hp] at upper
  change (ballChainGraph G step).edist (ballChainVertex G step n (root n))
    (ballChainVertex G step n x) ≤ (G n).edist (root n) x at upper
  rw [← chain_root_eq G root step rootStep] at upper
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.coe_ne_top _) (upper.trans within))
  apply le_antisymm upper
  simpa only [chainDistance_stage, edist_self, zero_add, hq] using
    chainDistance_walk G root step distStep q

include distStep in
private theorem chain_range (surj : ∀ n y, (G (n + 1)).edist (root (n + 1)) y ≤ (n : ENat) →
    ∃ x, step n x = y) {r n : ℕ} (h : r ≤ n) (y : V n)
    (near : (G n).edist (root n) y ≤ (r : ENat)) :
    ∃ x : V r, ballChainMap G step h x = y := by
  induction h with
  | refl => exact ⟨y, Nat.leRecOn_self _⟩
  | step h ih =>
    obtain ⟨z, rfl⟩ := surj _ y (near.trans (by exact_mod_cast h))
    rw [distStep] at near
    obtain ⟨x, hx⟩ := ih z near
    exact ⟨x, by rw [ballChainMap, Nat.leRecOn_succ h, ← ballChainMap, hx]⟩

include rootStep distStep in
/-- A chain of rooted finite graphs, embedded as the successive induced balls,
has a simple graph realization with exactly those rooted balls. -/
theorem exists_graph_of_rootedBall_chain
    (within : ∀ n x, (G n).edist (root n) x ≤ (n : ENat))
    (surj : ∀ n y, (G (n + 1)).edist (root (n + 1)) y ≤ (n : ENat) →
      ∃ x, step n x = y) :
    ∃ (U : Type) (H : SimpleGraph U) (o : U), H.Connected ∧
      ∀ n, RootedGraphIso (G n) (root n) (H.induce (rootedBall H o n))
        ⟨o, by simp [rootedBall]⟩ := by
  let U := BallChainVertices G step
  let H := ballChainGraph G step
  let o := ballChainVertex G step 0 (root 0)
  have connected : H.Connected := by
    apply (connected_iff_exists_forall_reachable H).mpr
    refine ⟨o, fun y ↦ ?_⟩
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk (ballChainEmb G step) y
    have ne := ne_top_of_le_ne_top (ENat.coe_ne_top n) (within n x)
    obtain ⟨w, _⟩ := exists_walk_of_edist_ne_top ne
    rw [show o = ballChainVertex G step n (root n) from chain_root_eq G root step rootStep n]
    exact ⟨w.map (ballChainEmbedding G step n).toHom⟩
  refine ⟨U, H, o, connected, fun r ↦ ?_⟩
  let f (x : V r) : rootedBall H o r := ⟨ballChainVertex G step r x,
    (chain_edist_stage G root step rootStep distStep r x (within r x)).le.trans (within r x)⟩
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨n, x, hx⟩ := DirectLimit.exists_eq_mk _ y.val
    let j := max n r
    have hnj : n ≤ j := le_max_left _ _
    have hrj : r ≤ j := le_max_right _ _
    have hy : y.val = ballChainVertex G step j (ballChainMap G step hnj x) :=
      hx.trans (DirectLimit.eq_of_le ⟨n, x⟩ j hnj)
    have near := y.property
    change H.edist o y.val ≤ (r : ENat) at near
    rw [hy, chain_edist_stage G root step rootStep distStep _ _ (within _ _)] at near
    obtain ⟨z, hz⟩ := chain_range G root step distStep surj hrj _ near
    refine ⟨z, Subtype.ext ?_⟩
    change ballChainVertex G step r z = y.val
    rw [hy, ← hz]
    exact DirectLimit.eq_of_le ⟨r, z⟩ j hrj
  let e := Equiv.ofBijective f ⟨fun _ _ eq ↦ (ballChainEmbedding G step r).toEmbedding.injective
    (congrArg Subtype.val eq), onto⟩
  refine ⟨⟨e, ?_⟩,
    Subtype.ext (chain_root_eq G root step rootStep r).symm⟩
  intro x y
  change (ballChainGraph G step).Adj
    (ballChainEmbedding G step r x) (ballChainEmbedding G step r y) ↔ _
  exact (ballChainEmbedding G step r).map_adj_iff

end

open private rootedModelSetoid rootedBallModel rootedBallModel_iso rootedBallIsoOfIso
  rootedBallIsoOfIso_root rootedBall_nested edist_eq_of_iso from Erdos64.ExpanderRootedBallLaws

/-- A sequence with one rooted graph type at each radius. -/
abbrev RootedBallProfile (D : ℕ) := ∀ r : ℕ, RootedGraphType (rootedBallBound D r)

/-- A finite labelled representative of a rooted ball type. -/
noncomputable def rootedTypeRepresentative {B : ℕ} (a : RootedGraphType B) :
    RootedGraphModel B :=
  Quotient.out a

/-- Rooted representatives are isomorphic exactly when they have the same type. -/
theorem rootedTypeRepresentative_iso_iff {B : ℕ} (a b : RootedGraphType B) :
    RootedGraphIso (rootedTypeRepresentative a).2.1 (rootedTypeRepresentative a).2.2
      (rootedTypeRepresentative b).2.1 (rootedTypeRepresentative b).2.2 ↔ a = b := by
  constructor
  · intro iso
    have eq := Quotient.sound (s := rootedModelSetoid B) iso
    change Quotient.mk _ (rootedTypeRepresentative a) =
      Quotient.mk _ (rootedTypeRepresentative b) at eq
    exact (Quotient.out_eq a).symm.trans (eq.trans (Quotient.out_eq b))
  · rintro rfl
    exact ⟨Iso.refl, rfl⟩

private theorem representative_ball_iso {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ u, G.degree u ≤ D) (o : V) (r : ℕ) {a : RootedGraphType (rootedBallBound D r)}
    (eq : rootedBallType G cap o r = a) :
    RootedGraphIso (G.induce (rootedBall G o r)) ⟨o, by simp [rootedBall]⟩
      (rootedTypeRepresentative a).2.1 (rootedTypeRepresentative a).2.2 := by
  obtain ⟨f, hf⟩ := rootedBallModel_iso G cap o r
  have eq' : (Quotient.mk (rootedModelSetoid _) (rootedBallModel G cap o r)) =
      Quotient.mk (rootedModelSetoid _) (rootedTypeRepresentative a) :=
    eq.trans (Quotient.out_eq a).symm
  obtain ⟨g, hg⟩ : RootedGraphIso _ _ _ _ := Quotient.exact eq'
  refine ⟨g.comp f, ?_⟩
  change g (f _) = _
  rw [hf, hg]

/-- A profile made of actual finite ball types, consistent at consecutive
radii, is realized by a single rooted simple graph. -/
theorem exists_graph_of_ballProfile {D : ℕ} (x : RootedBallProfile D)
    (actual : ∀ r, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n)
      (cap : ∀ v, G.degree v ≤ D), rootedBallType G cap o r = x r)
    (consistent : ∀ r, truncateRootedBallType (r := r + 1) r (x (r + 1)) = x r) :
    ∃ (U : Type) (H : SimpleGraph U) (o : U), H.Connected ∧
      ∀ r, RootedGraphIso (rootedTypeRepresentative (x r)).2.1
        (rootedTypeRepresentative (x r)).2.2 (H.induce (rootedBall H o r))
        ⟨o, by simp [rootedBall]⟩ := by
  let G (r : ℕ) := (rootedTypeRepresentative (x r)).2.1
  let o (r : ℕ) := (rootedTypeRepresentative (x r)).2.2
  have within (r : ℕ) (v : Fin (rootedTypeRepresentative (x r)).1.val) :
      (G r).edist (o r) v ≤ (r : ENat) := by
    obtain ⟨_, K, z, cap, eq⟩ := actual r
    obtain ⟨e, he⟩ := representative_ball_iso K cap z r eq
    obtain ⟨u, rfl⟩ := e.toEquiv.surjective v
    change (G r).edist (o r) (e u) ≤ (r : ENat)
    rw [show o r = e ⟨z, by simp [rootedBall]⟩ from he.symm, edist_eq_of_iso e,
      rootedBall_edist]
    exact u.property
  have stage (r : ℕ) : RootedGraphIso (G r) (o r)
      ((G (r + 1)).induce (rootedBall (G (r + 1)) (o (r + 1)) r))
      ⟨o (r + 1), by simp [rootedBall]⟩ := by
    obtain ⟨_, K, z, cap, big⟩ := actual (r + 1)
    have small := (truncate_rootedBallType K cap z (Nat.le_succ r)).symm.trans
      ((congrArg (truncateRootedBallType (r := r + 1) r) big).trans (consistent r))
    obtain ⟨e, he⟩ := representative_ball_iso K cap z (r + 1) big
    obtain ⟨f, hf⟩ := representative_ball_iso K cap z r small
    obtain ⟨nest, hn⟩ := rootedBall_nested K z (Nat.le_succ r)
    let cut := rootedBallIsoOfIso e he r
    refine ⟨cut.comp (nest.symm.comp f.symm), ?_⟩
    change cut (nest.symm (f.symm (rootedTypeRepresentative (x r)).2.2)) = _
    rw [← hf, RelIso.symm_apply_apply, ← hn, RelIso.symm_apply_apply]
    exact rootedBallIsoOfIso_root e he r
  choose e he using stage
  let step (r : ℕ) := (SimpleGraph.Embedding.induce (rootedBall (G (r + 1)) (o (r + 1)) r)).comp
    (e r).toEmbedding
  refine exists_graph_of_rootedBall_chain G o step ?_ ?_ within ?_
  · intro n
    exact congrArg Subtype.val (he n)
  · intro n v
    change (G (n + 1)).edist (o (n + 1)) ((e n v).val) = _
    rw [← rootedBall_edist (G (n + 1)) (o (n + 1)) n (e n v), ← he n,
      edist_eq_of_iso (e n)]
  · intro n y near
    obtain ⟨v, hv⟩ := (e n).toEquiv.surjective ⟨y, near⟩
    exact ⟨v, congrArg Subtype.val hv⟩

end Erdos64.ExpanderExactCycles
