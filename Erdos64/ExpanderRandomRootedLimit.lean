import Erdos64.ExpanderRootedGraphLimit
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology MeasureTheory
open scoped BigOperators Classical ENNReal

instance (B : ℕ) : MeasurableSpace (RootedGraphType B) := ⊤

instance (B : ℕ) : MeasurableSingletonClass (RootedGraphType B) := ⟨fun _ ↦ trivial⟩

private abbrev BallAt (D r : ℕ) := RootedGraphType (rootedBallBound D r)

private abbrev BallActual (D r : ℕ) (a : BallAt D r) :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (o : Fin n)
    (cap : ∀ v, G.degree v ≤ D), rootedBallType G cap o r = a

private theorem truncate_actual {D s r : ℕ} (hs : s ≤ r) {a : BallAt D r}
    (actual : BallActual D r a) :
    BallActual D s (truncateRootedBallType s a) := by
  obtain ⟨n, G, o, cap, rfl⟩ := actual
  exact ⟨n, G, o, cap, (truncate_rootedBallType G cap o hs).symm⟩

private theorem truncate_truncate_actual {D s r t : ℕ} (hs : s ≤ r) (hr : r ≤ t)
    {a : BallAt D t} (actual : BallActual D t a) :
    truncateRootedBallType (D := D) (r := r) s (truncateRootedBallType r a) =
      truncateRootedBallType s a := by
  obtain ⟨n, G, o, cap, rfl⟩ := actual
  rw [truncate_rootedBallType G cap o hr, truncate_rootedBallType G cap o hs,
    truncate_rootedBallType G cap o (hs.trans hr)]

private abbrev BallPrefix (D : ℕ) (I : Finset ℕ) := ∀ i : I, BallAt D i

private noncomputable def ballot {D : ℕ} (I : Finset ℕ) :
    BallAt D (I.sup id) → BallPrefix D I :=
  fun a i ↦ truncateRootedBallType i.val a

private noncomputable def ballFamily {D : ℕ} (p : ∀ r, BallAt D r → ℝ) (I : Finset ℕ) :
    Measure (BallPrefix D I) :=
  ∑ a, ENNReal.ofReal (p (I.sup id) a) • Measure.dirac (ballot I a)

private theorem ballFamily_apply {D : ℕ} (p : ∀ r, BallAt D r → ℝ) (I : Finset ℕ)
    (S : Set (BallPrefix D I)) (hs : MeasurableSet S) :
    ballFamily p I S = ∑ a, if ballot I a ∈ S then ENNReal.ofReal (p (I.sup id) a) else 0 := by
  rw [ballFamily, Measure.finset_sum_apply]
  apply sum_congr rfl
  intro a _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs]
  by_cases h : ballot I a ∈ S <;> simp [Set.indicator, h]

private theorem ballFamily_probability {D : ℕ} (p : ∀ r, BallAt D r → ℝ)
    (nn : ∀ r a, 0 ≤ p r a) (total : ∀ r, ∑ a, p r a = 1) (I : Finset ℕ) :
    IsProbabilityMeasure (ballFamily p I) := by
  constructor
  rw [ballFamily_apply p I _ MeasurableSet.univ]
  simp only [Set.mem_univ, if_true]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ nn _ a), total, ENNReal.ofReal_one]

private theorem sum_ofReal_truncate {D s r : ℕ} (p : ∀ r, BallAt D r → ℝ)
    (nn : ∀ r a, 0 ≤ p r a)
    (compat : ∀ a : BallAt D s,
      p s a = ∑ b with truncateRootedBallType (r := r) s b = a, p r b)
    (P : BallAt D s → Prop) :
    (∑ b : BallAt D r, if P (truncateRootedBallType s b) then ENNReal.ofReal (p r b) else 0) =
      ∑ a : BallAt D s, if P a then ENNReal.ofReal (p s a) else 0 := by
  classical
  have eq (a : BallAt D s) : ENNReal.ofReal (p s a) =
      ∑ b : BallAt D r, if truncateRootedBallType s b = a then ENNReal.ofReal (p r b) else 0 := by
    rw [compat a, ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ nn _ b), sum_filter]
  symm
  calc
    _ = ∑ a : BallAt D s, ∑ b : BallAt D r,
        if truncateRootedBallType s b = a ∧ P a then ENNReal.ofReal (p r b) else 0 := by
      apply sum_congr rfl
      intro a _
      rw [eq a]
      by_cases hit : P a <;> simp [hit]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_eq_single (truncateRootedBallType s b)]
      · simp
      · intro a _ ne
        simp [ne.symm]
      · simp

private theorem ballFamily_projective {D : ℕ} (p : ∀ r, BallAt D r → ℝ)
    (nn : ∀ r a, 0 ≤ p r a)
    (support : ∀ r a, p r a ≠ 0 → BallActual D r a)
    (compat : ∀ s r, s ≤ r → ∀ a : BallAt D s,
      p s a = ∑ b with truncateRootedBallType (r := r) s b = a, p r b) :
    IsProjectiveMeasureFamily (ballFamily p) := by
  intro I J sub
  ext S hs
  have m : Measurable (Finset.restrict₂ sub : BallPrefix D I → BallPrefix D J) :=
    measurable_pi_lambda _ (fun _ ↦ measurable_pi_apply _)
  rw [Measure.map_apply m hs, ballFamily_apply p I _ (m hs), ballFamily_apply p J S hs,
    ← sum_ofReal_truncate p nn (compat _ _ (sup_mono sub)) (fun a ↦ ballot J a ∈ S)]
  apply sum_congr rfl
  intro b _
  by_cases zero : p (I.sup id) b = 0
  · simp [zero]
  · have eq : Finset.restrict₂ sub (ballot I b) =
        ballot J (truncateRootedBallType (J.sup id) b) := by
      funext j
      exact (truncate_truncate_actual (le_sup (f := id) j.property)
        (sup_mono sub) (support _ _ zero)).symm
    simp only [Set.mem_preimage, eq]

private theorem ballContent_sigmaSubadditive {D : ℕ}
    {p : ∀ r, BallAt D r → ℝ} (h : IsProjectiveMeasureFamily (ballFamily p)) :
    (projectiveFamilyContent h).IsSigmaSubadditive := by
  letI (B : ℕ) : TopologicalSpace (RootedGraphType B) := ⊥
  letI (B : ℕ) : DiscreteTopology (RootedGraphType B) := ⟨rfl⟩
  have clopen (s : Set (RootedBallProfile D))
      (hs : s ∈ measurableCylinders (BallAt D)) : IsOpen s ∧ IsClosed s := by
    obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders s).mp hs
    exact ⟨(isOpen_discrete S).preimage (Finset.continuous_restrict I),
      (isClosed_discrete S).preimage (Finset.continuous_restrict I)⟩
  intro f hf hu
  obtain ⟨I, cover⟩ := (clopen _ hu).2.isCompact.elim_finite_subcover f
    (fun n ↦ (clopen _ (hf n)).1) (Set.Subset.rfl)
  have eq : (⋃ n, f n) = ⋃ n ∈ I, f n := subset_antisymm cover
    (Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion f n)
  calc
    _ = projectiveFamilyContent h (⋃ n ∈ I, f n) := congrArg (projectiveFamilyContent h) eq
    _ ≤ ∑ n ∈ I, projectiveFamilyContent h (f n) :=
      addContent_biUnion_le isSetRing_measurableCylinders (fun n _ ↦ hf n)
    _ ≤ _ := ENNReal.sum_le_tsum _

private noncomputable def ballProfileMeasure {D : ℕ}
    {p : ∀ r, BallAt D r → ℝ} (h : IsProjectiveMeasureFamily (ballFamily p)) :
    Measure (RootedBallProfile D) :=
  (projectiveFamilyContent h).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge (ballContent_sigmaSubadditive h)

private theorem ballProfileMeasure_cylinder {D : ℕ} {p : ∀ r, BallAt D r → ℝ}
    (h : IsProjectiveMeasureFamily (ballFamily p)) (I : Finset ℕ)
    (S : Set (BallPrefix D I)) (hs : MeasurableSet S) :
    ballProfileMeasure h (cylinder I S) = ballFamily p I S := by
  rw [ballProfileMeasure, AddContent.measure_eq, projectiveFamilyContent_cylinder h hs]
  · exact generateFrom_measurableCylinders.symm
  · exact cylinder_mem_measurableCylinders _ _ hs

private theorem ballProfileMeasure_marginal {D : ℕ} {p : ∀ r, BallAt D r → ℝ}
    (h : IsProjectiveMeasureFamily (ballFamily p)) (nn : ∀ r a, 0 ≤ p r a)
    (compat : ∀ s r, s ≤ r → ∀ a : BallAt D s,
      p s a = ∑ b with truncateRootedBallType (r := r) s b = a, p r b)
    (I : Finset ℕ) (r : I) (a : BallAt D r) :
    ballProfileMeasure h {x | x r.val = a} = ENNReal.ofReal (p r.val a) := by
  classical
  let S : Set (BallPrefix D I) := {z | z r = a}
  have hs : MeasurableSet S := (Set.toFinite S).measurableSet
  change ballProfileMeasure h (cylinder I S) = _
  rw [ballProfileMeasure_cylinder h I S hs, ballFamily_apply p I S hs]
  change (∑ b, if truncateRootedBallType r.val b = a then
    ENNReal.ofReal (p (I.sup id) b) else 0) = _
  have le : r.val ≤ I.sup id := le_sup (f := id) r.property
  rw [sum_ofReal_truncate p nn (compat r.val (I.sup id) le) (· = a)]
  simp

private theorem ballProfileMeasure_ae_prefix {D : ℕ} {p : ∀ r, BallAt D r → ℝ}
    (h : IsProjectiveMeasureFamily (ballFamily p))
    (support : ∀ r a, p r a ≠ 0 → BallActual D r a)
    (I : Finset ℕ) (P : BallPrefix D I → Prop)
    (good : ∀ a, BallActual D (I.sup id) a → P (ballot I a)) :
    ∀ᵐ x ∂ballProfileMeasure h, P (I.restrict x) := by
  let S : Set (BallPrefix D I) := {z | ¬ P z}
  have hs : MeasurableSet S := (Set.toFinite S).measurableSet
  rw [ae_iff]
  change ballProfileMeasure h (cylinder I S) = 0
  rw [ballProfileMeasure_cylinder h I S hs, ballFamily_apply p I S hs]
  apply sum_eq_zero
  intro a _
  by_cases zero : p (I.sup id) a = 0
  · simp [zero]
  · simp [S, good a (support _ _ zero)]

/-- A sample of the rooted limit, with its actual vertex type and simple graph. -/
structure RootedLimitSample where
  vertices : Type
  graph : SimpleGraph vertices
  root : vertices
  connected : graph.Connected

/-- The radius-`r` ball of a graph sample has the specified rooted isomorphism type. -/
def RootedLimitSample.hasBallType (g : RootedLimitSample) {D : ℕ} (r : ℕ)
    (a : RootedGraphType (rootedBallBound D r)) : Prop :=
  RootedGraphIso (rootedTypeRepresentative a).2.1 (rootedTypeRepresentative a).2.2
    (g.graph.induce (rootedBall g.graph g.root r)) ⟨g.root, by simp [rootedBall]⟩

private def twoRadii (r : ℕ) : Finset ℕ := {r, r + 1}

private def smallRadius (r : ℕ) : twoRadii r := ⟨r, by simp [twoRadii]⟩

private def largeRadius (r : ℕ) : twoRadii r := ⟨r + 1, by simp [twoRadii]⟩

private def prefixGood {D : ℕ} (r : ℕ) (z : BallPrefix D (twoRadii r)) : Prop :=
  BallActual D r (z (smallRadius r)) ∧
    truncateRootedBallType r (z (largeRadius r)) = z (smallRadius r)

private def goodProfiles (D : ℕ) : Set (RootedBallProfile D) :=
  {x | ∀ r, prefixGood r ((twoRadii r).restrict x)}

private theorem goodProfiles_measurable (D : ℕ) : MeasurableSet (goodProfiles D) := by
  rw [show goodProfiles D = ⋂ r : ℕ, cylinder (twoRadii r) {z | prefixGood (D := D) r z} by
    ext x
    simp only [goodProfiles, Set.mem_setOf_eq, Set.mem_iInter, cylinder, Set.mem_preimage]]
  exact MeasurableSet.iInter (fun r ↦
    (measurable_pi_lambda _ (fun _ ↦ measurable_pi_apply _))
      ((Set.toFinite {z : BallPrefix D (twoRadii r) | prefixGood r z}).measurableSet))

private theorem goodProfiles_ae {D : ℕ} {p : ∀ r, BallAt D r → ℝ}
    (h : IsProjectiveMeasureFamily (ballFamily p))
    (support : ∀ r a, p r a ≠ 0 → BallActual D r a) :
    ∀ᵐ x ∂ballProfileMeasure h, x ∈ goodProfiles D := by
  apply ae_all_iff.mpr
  intro r
  apply ballProfileMeasure_ae_prefix h support (twoRadii r) (prefixGood r)
  intro a actual
  have lo : r ≤ (twoRadii r).sup id := le_sup (f := id) (smallRadius r).property
  have hi : r + 1 ≤ (twoRadii r).sup id := le_sup (f := id) (largeRadius r).property
  exact ⟨truncate_actual lo actual, truncate_truncate_actual (Nat.le_succ r) hi actual⟩

private theorem graphForProfile_exists {D : ℕ} (x : RootedBallProfile D)
    (good : x ∈ goodProfiles D) : ∃ g : RootedLimitSample, ∀ r, g.hasBallType r (x r) := by
  obtain ⟨V, G, root, conn, balls⟩ :=
    exists_graph_of_ballProfile x (fun r ↦ (good r).1) (fun r ↦ (good r).2)
  exact ⟨⟨V, G, root, conn⟩, balls⟩

private def singletonSample : RootedLimitSample :=
  ⟨Unit, ⊥, (), connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩⟩

private noncomputable def graphForProfile {D : ℕ} (x : RootedBallProfile D) : RootedLimitSample :=
  if good : x ∈ goodProfiles D then Classical.choose (graphForProfile_exists x good)
  else singletonSample

private theorem graphForProfile_ball_iff {D : ℕ} (x : RootedBallProfile D)
    (good : x ∈ goodProfiles D) (r : ℕ) (a : BallAt D r) :
    (graphForProfile x).hasBallType r a ↔ x r = a := by
  have same : (graphForProfile x).hasBallType r (x r) := by
    rw [graphForProfile, dif_pos good]
    exact Classical.choose_spec (graphForProfile_exists x good) r
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := same
    apply (rootedTypeRepresentative_iso_iff (x r) a).mp
    refine ⟨f.symm.comp e, ?_⟩
    change f.symm (e _) = _
    rw [he, ← hf, RelIso.symm_apply_apply]
  · rintro rfl
    exact same

private theorem graphForProfile_ball_measurable {D : ℕ} (r : ℕ) (a : BallAt D r) :
    MeasurableSet {x : RootedBallProfile D | (graphForProfile x).hasBallType r a} := by
  let S : Set (RootedBallProfile D) := {x | x r = a}
  let T : Set (RootedBallProfile D) := {x | singletonSample.hasBallType r a}
  have hmS : MeasurableSet S := (measurable_pi_apply r) (measurableSet_singleton a)
  have hmT : MeasurableSet T := by
    by_cases h : singletonSample.hasBallType r a <;> simp [T, h]
  have eq : {x : RootedBallProfile D | (graphForProfile x).hasBallType r a} =
      (goodProfiles D).ite S T := by
    ext x
    by_cases good : x ∈ goodProfiles D
    · simpa [Set.ite, good, S] using
        graphForProfile_ball_iff x good r a
    · simp [Set.ite, graphForProfile, good, T]
  rw [eq]
  exact (goodProfiles_measurable D).ite hmS hmT

private theorem ballMass_limit_supported {n : ℕ → ℕ} (H : ∀ i, SimpleGraph (Fin (n i)))
    {D : ℕ} (cap : ∀ i v, (H i).degree v ≤ D)
    (f : ℕ → ℕ) (p : ∀ r, BallAt D r → ℝ)
    (lim : ∀ r a, Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a)
      atTop (𝓝 (p r a))) (r : ℕ) (a : BallAt D r) (nz : p r a ≠ 0) :
    BallActual D r a := by
  by_contra no
  have zero (i : ℕ) : uniformRootBallMass (H (f i)) (cap (f i)) r a = 0 := by
    unfold uniformRootBallMass
    apply sum_eq_zero
    intro o _
    rw [if_neg (fun eq ↦ no ⟨_, H (f i), o, cap (f i), eq⟩)]
  apply nz
  exact tendsto_nhds_unique (lim r a) (by simp_rw [zero]; exact tendsto_const_nhds)

/-- A subsequential limit of the uniform-root ball laws can be sampled as a
rooted simple graph. Its measurable ball events have exactly the limiting masses. -/
theorem exists_random_rooted_limit_of_ballMass_limit {n : ℕ → ℕ}
    (H : ∀ i, SimpleGraph (Fin (n i))) {D : ℕ} (cap : ∀ i v, (H i).degree v ≤ D)
    (f : ℕ → ℕ) (p : ∀ r, RootedGraphType (rootedBallBound D r) → ℝ)
    (nn : ∀ r a, 0 ≤ p r a) (total : ∀ r, ∑ a, p r a = 1)
    (lim : ∀ r a, Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a)
      atTop (𝓝 (p r a))) :
    ∃ (μ : Measure (RootedBallProfile D)) (sample : RootedBallProfile D → RootedLimitSample),
      IsProbabilityMeasure μ ∧ ∀ r a,
        MeasurableSet {x | (sample x).hasBallType r a} ∧
        μ {x | (sample x).hasBallType r a} = ENNReal.ofReal (p r a) := by
  have compat (s r : ℕ) (hs : s ≤ r) (a : BallAt D s) :=
    uniformRootBallMass_limit_compatible H cap f p lim hs a
  have support := ballMass_limit_supported H cap f p lim
  let h := ballFamily_projective p nn support compat
  let μ := ballProfileMeasure h
  have prob : IsProbabilityMeasure μ := by
    constructor
    rw [← cylinder_univ (∅ : Finset ℕ), ballProfileMeasure_cylinder h _ _ MeasurableSet.univ]
    exact (ballFamily_probability p nn total ∅).measure_univ
  refine ⟨μ, graphForProfile, prob, fun r a ↦ ⟨graphForProfile_ball_measurable r a, ?_⟩⟩
  have ae : {x : RootedBallProfile D | (graphForProfile x).hasBallType r a}
      =ᵐ[μ] {x | x r = a} := by
    filter_upwards [goodProfiles_ae h support] with x good
    exact propext (graphForProfile_ball_iff x good r a)
  rw [measure_congr ae]
  exact ballProfileMeasure_marginal h nn compat {r} ⟨r, mem_singleton_self r⟩ a

/-- Along one common subsequence the uniform-root ball laws converge to the
ball marginals of a random rooted simple graph. -/
theorem exists_random_rooted_limit {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D : ℕ} (cap : ∀ i v, (H i).degree v ≤ D) :
    ∃ (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D))
      (sample : RootedBallProfile D → RootedLimitSample),
      StrictMono f ∧ IsProbabilityMeasure μ ∧ ∀ r a,
        MeasurableSet {x | (sample x).hasBallType r a} ∧
        Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
          (𝓝 (μ {x | (sample x).hasBallType r a}).toReal) := by
  obtain ⟨f, mono, p, nn, total, lim, _⟩ := exists_compatible_uniformRootBallMass_subseq H cap
  obtain ⟨μ, sample, prob, marginal⟩ := exists_random_rooted_limit_of_ballMass_limit H cap f p
    nn total lim
  refine ⟨f, μ, sample, mono, prob, fun r a ↦ ⟨(marginal r a).1, ?_⟩⟩
  rw [(marginal r a).2, ENNReal.toReal_ofReal (nn r a)]
  exact lim r a

private theorem RootedLimitSample.ballType_unique (g : RootedLimitSample) {D r : ℕ}
    {a b : BallAt D r} (ha : g.hasBallType r a) (hb : g.hasBallType r b) : a = b := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨f, hf⟩ := hb
  apply (rootedTypeRepresentative_iso_iff a b).mp
  refine ⟨f.symm.comp e, ?_⟩
  change f.symm (e _) = _
  rw [he, ← hf, RelIso.symm_apply_apply]

open private rootedBallIsoOfIso rootedBallIsoOfIso_root rootedBall_nested
  from Erdos64.ExpanderRootedBallLaws
open private representative_ball_iso from Erdos64.ExpanderRootedGraphLimit

private theorem RootedLimitSample.match_ball_of_type (g : RootedLimitSample) {D r : ℕ}
    {V : Type*} [Fintype V] (G : SimpleGraph V) (cap : ∀ v, G.degree v ≤ D)
    (o : V) (a : BallAt D r) (hg : g.hasBallType r a) (hG : rootedBallType G cap o r = a) :
    RootedGraphIso (g.graph.induce (rootedBall g.graph g.root r)) ⟨g.root, by simp [rootedBall]⟩
      (G.induce (rootedBall G o r)) ⟨o, by simp [rootedBall]⟩ := by
  obtain ⟨e, he⟩ := hg
  -- Compare the finite ball with the same representative as the sample.
  obtain ⟨f, hf⟩ := representative_ball_iso G cap o r hG
  refine ⟨f.symm.comp e.symm, ?_⟩
  change f.symm (e.symm _) = _
  rw [← he, RelIso.symm_apply_apply, ← hf, RelIso.symm_apply_apply]

private theorem restrict_ball_match {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (o : V) (p : W) {s r : ℕ} (hs : s ≤ r)
    (matchR : RootedGraphIso (G.induce (rootedBall G o r)) ⟨o, by simp [rootedBall]⟩
      (H.induce (rootedBall H p r)) ⟨p, by simp [rootedBall]⟩) :
    RootedGraphIso (G.induce (rootedBall G o s)) ⟨o, by simp [rootedBall]⟩
      (H.induce (rootedBall H p s)) ⟨p, by simp [rootedBall]⟩ := by
  obtain ⟨e, he⟩ := matchR
  obtain ⟨g, hg⟩ := rootedBall_nested G o hs
  obtain ⟨h, hh⟩ := rootedBall_nested H p hs
  let f := rootedBallIsoOfIso e he s
  refine ⟨h.comp (f.comp g.symm), ?_⟩
  change h (f (g.symm _)) = _
  rw [← hg, RelIso.symm_apply_apply, rootedBallIsoOfIso_root e he s, hh]

/-- Any random rooted graph with the limiting uniform-root marginals is almost
surely a local limit of suitable roots on that very sequence of finite graphs.
The root can depend on the sample and the graph index. -/
theorem ae_rootedLocallyConverges_of_ball_marginals {n : ℕ → ℕ}
    [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    {D : ℕ} (cap : ∀ i v, (H i).degree v ≤ D) (μ : Measure (RootedBallProfile D))
    [IsProbabilityMeasure μ] (sample : RootedBallProfile D → RootedLimitSample)
    (marginal : ∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
      Tendsto (fun i ↦ uniformRootBallMass (H i) (cap i) r a) atTop
        (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) :
    ∀ᵐ x ∂μ, ∃ root : ∀ i, Fin (n i),
      RootedLocallyConverges (sample x).graph (sample x).root H root := by
  classical
  have atRadius (r : ℕ) : ∀ᵐ x ∂μ, ∃ a : BallAt D r,
      (sample x).hasBallType r a ∧ (μ {y | (sample y).hasBallType r a}).toReal > 0 := by
    let E (a : BallAt D r) : Set (RootedBallProfile D) := {x | (sample x).hasBallType r a}
    let P := univ.filter (fun a : BallAt D r ↦ 0 < (μ (E a)).toReal)
    have total : ∑ a, (μ (E a)).toReal = 1 := by
      have lim := tendsto_finset_sum univ (fun a _ ↦ (marginal r a).2)
      have eq : (fun i ↦ ∑ a, uniformRootBallMass (H i) (cap i) r a) = fun _ ↦ (1 : ℝ) :=
        funext (fun i ↦ sum_uniformRootBallMass (H i) (cap i) r)
      rw [eq] at lim
      exact tendsto_nhds_unique lim tendsto_const_nhds
    have totalP : ∑ a ∈ P, (μ (E a)).toReal = 1 := by
      rw [← total, sum_filter]
      exact sum_congr rfl (fun a _ ↦ by
        by_cases h : 0 < (μ (E a)).toReal
        · simp [h]
        · simp [le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg])
    have dis : (↑P : Set (BallAt D r)).PairwiseDisjoint E := by
      intro a _ b _ ne
      exact Set.disjoint_left.mpr (fun x ha hb ↦ ne (RootedLimitSample.ballType_unique _ ha hb))
    have measure : μ (⋃ a ∈ P, E a) = 1 := by
      rw [measure_biUnion_finset dis (fun a _ ↦ (marginal r a).1)]
      calc
        _ = ENNReal.ofReal (∑ a ∈ P, (μ (E a)).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
          exact sum_congr rfl (fun a _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm)
        _ = _ := by rw [totalP, ENNReal.ofReal_one]
    have aeMem : ∀ᵐ x ∂μ, x ∈ ⋃ a ∈ P, E a := by
      have hm : MeasurableSet (⋃ a ∈ P, E a) :=
        P.finite_toSet.measurableSet_biUnion (fun a _ ↦ (marginal r a).1)
      exact (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr (measure.trans measure_univ.symm)
    filter_upwards [aeMem] with x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨a, hxa, (mem_filter.mp ha).2⟩
  filter_upwards [ae_all_iff.mpr atRadius] with x all
  let fits (i r : ℕ) := ∃ o : Fin (n i),
    RootedGraphIso ((sample x).graph.induce (rootedBall (sample x).graph (sample x).root r))
      ⟨(sample x).root, by simp [rootedBall]⟩
      ((H i).induce (rootedBall (H i) o r)) ⟨o, by simp [rootedBall]⟩
  have eventual (r : ℕ) : ∀ᶠ i in atTop, fits i r := by
    obtain ⟨a, hx, pos⟩ := all r
    filter_upwards [tendsto_const_nhds.eventually_lt (marginal r a).2 pos] with i hi
    have existsRoot : ∃ o : Fin (n i), rootedBallType (H i) (cap i) o r = a := by
      by_contra no
      have zero : uniformRootBallMass (H i) (cap i) r a = 0 := by
        unfold uniformRootBallMass
        exact sum_eq_zero (fun o _ ↦ if_neg (fun h ↦ no ⟨o, h⟩))
      exact (lt_irrefl (0 : ℝ)) (zero ▸ hi)
    obtain ⟨o, ho⟩ := existsRoot
    exact ⟨o, (sample x).match_ball_of_type (H i) (cap i) o a hx ho⟩
  let radius (i : ℕ) := Nat.findGreatest (fits i) i
  let root (i : ℕ) : Fin (n i) :=
    if h : fits i (radius i) then Classical.choose h else Classical.arbitrary _
  refine ⟨root, fun r ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual r)
  refine ⟨max N r, fun i hi ↦ ?_⟩
  have hit := hN i ((le_max_left _ _).trans hi)
  have le : r ≤ i := (le_max_right _ _).trans hi
  have enough : r ≤ radius i := Nat.le_findGreatest le hit
  have matchRadius : fits i (radius i) := Nat.findGreatest_spec le hit
  have matchRoot := Classical.choose_spec matchRadius
  have sub := restrict_ball_match _ _ _ _ enough matchRoot
  obtain ⟨e, he⟩ := sub
  rw [show root i = Classical.choose matchRadius from dif_pos matchRadius]
  exact ⟨e, congrArg Subtype.val he⟩

/-- The common subsequence giving the ball laws also approximates almost every
sample by a sample-dependent choice of one root per finite graph. -/
theorem exists_random_rooted_limit_with_local_approximation {n : ℕ → ℕ}
    [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    {D : ℕ} (cap : ∀ i v, (H i).degree v ≤ D) :
    ∃ (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D))
      (sample : RootedBallProfile D → RootedLimitSample),
      StrictMono f ∧ IsProbabilityMeasure μ ∧
        (∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
          Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
            (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) ∧
        ∀ᵐ x ∂μ, ∃ root : ∀ i, Fin (n (f i)),
          RootedLocallyConverges (sample x).graph (sample x).root (fun i ↦ H (f i)) root := by
  obtain ⟨f, μ, sample, mono, prob, marginal⟩ := exists_random_rooted_limit H cap
  letI := prob
  exact ⟨f, μ, sample, mono, prob, marginal,
    ae_rootedLocallyConverges_of_ball_marginals (fun i ↦ H (f i)) (fun i ↦ cap (f i))
      μ sample marginal⟩

open private edist_le_add_one_of_adj rootedBallIso_edist_le from Erdos64.ExpanderEscapeArcs

/-- The vertices adjacent to a given vertex in a connected rooted limit lie in
a finite rooted ball. -/
theorem RootedLocallyConverges.finite_neighborSet {V : Type*} {W : ℕ → Type*}
    [∀ i, Finite (W i)] (G : SimpleGraph V) {o : V} (H : ∀ i, SimpleGraph (W i))
    (root : ∀ i, W i) (loc : RootedLocallyConverges G o H root) (conn : G.Connected) (u : V) :
    Finite (G.neighborSet u) := by
  obtain ⟨p⟩ := conn o u
  obtain ⟨N, matchBall⟩ := loc (p.length + 1)
  obtain ⟨e, _⟩ := matchBall N le_rfl
  have within (v : G.neighborSet u) : (v : V) ∈ rootedBall G o (p.length + 1) := by
    change G.edist o (v : V) ≤ ((p.length + 1 : ℕ) : ENat)
    rw [Nat.cast_add, Nat.cast_one]
    exact (edist_le_add_one_of_adj v.property).trans (add_le_add_right p.edist_le 1)
  exact Finite.of_injective (fun v : G.neighborSet u ↦ e ⟨v, within v⟩)
    (fun a b eq ↦ Subtype.ext (congrArg (fun x : rootedBall G o (p.length + 1) ↦ (x : V))
      (e.toEquiv.injective eq)))

private def neighborSetEquivInduce {V : Type*} {G : SimpleGraph V} {s : Set V} (u : s)
    (inside : G.neighborSet u ⊆ s) : G.neighborSet u ≃ (G.induce s).neighborSet u where
  toFun v := ⟨⟨v, inside v.property⟩, v.property⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem degree_eq_of_rootedBallIso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} [∀ u, Fintype (G.neighborSet u)] [∀ v, Fintype (H.neighborSet v)]
    {o : V} {p : W} {r : ℕ}
    (e : G.induce (rootedBall G o (r + 1)) ≃g H.induce (rootedBall H p (r + 1)))
    (he : (e ⟨o, by simp [rootedBall]⟩ : W) = p) (u : rootedBall G o (r + 1))
    (hu : G.edist o u ≤ (r : ENat)) :
    G.degree u = H.degree (e u) := by
  have source : G.neighborSet u ⊆ rootedBall G o (r + 1) := by
    intro v hv
    change G.edist o v ≤ ((r + 1 : ℕ) : ENat)
    rw [Nat.cast_add, Nat.cast_one]
    exact (edist_le_add_one_of_adj hv).trans (add_le_add_right hu 1)
  have target : H.neighborSet (e u) ⊆ rootedBall H p (r + 1) := by
    intro v hv
    change H.edist p v ≤ ((r + 1 : ℕ) : ENat)
    rw [Nat.cast_add, Nat.cast_one]
    exact (edist_le_add_one_of_adj hv).trans
      (add_le_add_right ((rootedBallIso_edist_le e he u).trans hu) 1)
  rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr ((neighborSetEquivInduce u source).trans
    ((e.mapNeighborSet u).trans (neighborSetEquivInduce (e u) target).symm))

/-- A rooted radius-one ball identifies all neighbors of the root. -/
theorem RootedLocallyConverges.eventually_root_degree_eq {V : Type*} {W : ℕ → Type*}
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V} (H : ∀ i, SimpleGraph (W i))
    [∀ i v, Fintype ((H i).neighborSet v)] (root : ∀ i, W i)
    (loc : RootedLocallyConverges G o H root) :
    ∃ N : ℕ, ∀ i ≥ N, G.degree o = (H i).degree (root i) := by
  obtain ⟨N, matchBall⟩ := loc 1
  refine ⟨N, fun i hi ↦ ?_⟩
  obtain ⟨e, he⟩ := matchBall i hi
  have eq : G.degree o = (H i).degree (e ⟨o, by simp [rootedBall]⟩ : W i) :=
    degree_eq_of_rootedBallIso (r := 0) e he ⟨o, by simp [rootedBall]⟩ (by simp)
  rwa [he] at eq

/-- Each vertex is interior to a sufficiently large rooted ball, so its degree
is the degree of a vertex in one of the approximating graphs. -/
theorem RootedLocallyConverges.degree_bounds {V : Type*} {W : ℕ → Type*}
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V} (H : ∀ i, SimpleGraph (W i))
    [∀ i v, Fintype ((H i).neighborSet v)] (root : ∀ i, W i)
    (loc : RootedLocallyConverges G o H root) (conn : G.Connected) {d D : ℕ}
    (bounds : ∀ i v, d ≤ (H i).degree v ∧ (H i).degree v ≤ D) (u : V) :
    d ≤ G.degree u ∧ G.degree u ≤ D := by
  obtain ⟨p⟩ := conn o u
  obtain ⟨N, matchBall⟩ := loc (p.length + 1)
  obtain ⟨e, he⟩ := matchBall N le_rfl
  let v : rootedBall G o (p.length + 1) :=
    ⟨u, p.edist_le.trans (by exact_mod_cast Nat.le_succ p.length)⟩
  rw [show G.degree u = (H N).degree (e v) from
    degree_eq_of_rootedBallIso e he v p.edist_le]
  exact bounds N (e v)

/-- For growing two-connected expanders, the sampled rooted limit almost surely
has no finite shore behind at most one deleted vertex and has the exponential
heat-kernel bound, witnessed on the same finite-graph subsequence. -/
theorem exists_random_expander_limit {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D : ℕ} {h : ℝ} (positive : 0 < D) (hpos : 0 < h)
    (cap : ∀ i v, (H i).degree v ≤ D) (orders : Tendsto n atTop atTop)
    (expands : ∀ i (S : Finset (Fin (n i))), 2 * S.card ≤ n i →
      h * (S.card : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard)
    (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected) :
    ∃ (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D))
      (sample : RootedBallProfile D → RootedLimitSample),
      StrictMono f ∧ IsProbabilityMeasure μ ∧
        (∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
          Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
            (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) ∧
        ∀ᵐ x ∂μ, ∃ root : ∀ i, Fin (n (f i)),
          RootedLocallyConverges (sample x).graph (sample x).root (fun i ↦ H (f i)) root ∧
          NoFiniteShore (sample x).graph 1 ∧
          ∃ localFinite : ∀ u, Fintype ((sample x).graph.neighborSet u),
            letI := localFinite
            ∀ (t : ℕ) u v,
              localWalkMean (lazySuccessors (sample x).graph) (localLazyKernel (sample x).graph D)
                t u (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ mixingRate D h ^ t := by
  obtain ⟨f, μ, sample, mono, prob, marginal, approximate⟩ :=
    exists_random_rooted_limit_with_local_approximation H cap
  have growth : Tendsto (fun i ↦ Fintype.card (Fin (n (f i)))) atTop atTop := by
    simpa only [Fintype.card_fin] using orders.comp mono.tendsto_atTop
  refine ⟨f, μ, sample, mono, prob, marginal, ?_⟩
  filter_upwards [approximate] with x hx
  obtain ⟨root, loc⟩ := hx
  letI finiteNeighbors (u : (sample x).vertices) :
      Finite ((sample x).graph.neighborSet u) :=
    loc.finite_neighborSet _ _ root (sample x).connected u
  letI localFinite (u : (sample x).vertices) :
      Fintype ((sample x).graph.neighborSet u) := Fintype.ofFinite _
  refine ⟨root, loc, ?_, localFinite, ?_⟩
  · exact loc.noFiniteShore_one _ _ root (sample x).connected growth
      (fun i ↦ conn (f i)) (fun i ↦ deleted (f i))
  · exact loc.heatKernel_le _ _ root (sample x).connected growth positive hpos
      (fun i ↦ cap (f i)) (fun i S small ↦ expands (f i) S (by simpa using small))

private theorem rootOnShortCycle_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {o : V} {m₀ : ℕ} (h : RootOnShortCycle G o m₀) :
    RootOnShortCycle H (f o) m₀ := by
  obtain ⟨a, c, cycle, len, mem⟩ := h
  refine ⟨f a, c.map f.toHom, cycle.map f.toEmbedding.injective, ?_, ?_⟩
  · simpa using len
  · rw [Walk.support_map]
    exact List.mem_map_of_mem mem

private theorem rootOnShortCycle_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o : V} {p : W} {m₀ : ℕ} (iso : RootedGraphIso G o H p) :
    RootOnShortCycle G o m₀ ↔ RootOnShortCycle H p m₀ := by
  obtain ⟨e, he⟩ := iso
  have hInv : e.symm p = o := by rw [← he, RelIso.symm_apply_apply]
  constructor
  · intro h
    have mapped : RootOnShortCycle H (e o) m₀ := rootOnShortCycle_map e.toEmbedding h
    rwa [he] at mapped
  · intro h
    have mapped : RootOnShortCycle G (e.symm p) m₀ := rootOnShortCycle_map e.symm.toEmbedding h
    rwa [hInv] at mapped

open private walk_in_rootedBall from Erdos64.ExpanderEscapeArcs

/-- Whether the root lies on a short cycle is determined by the induced rooted
ball of radius `m₀`, uniformly over finite and infinite graphs. -/
theorem rootOnShortCycle_iff_rootedBall {V : Type*} (G : SimpleGraph V) (o : V) (m₀ : ℕ) :
    RootOnShortCycle G o m₀ ↔
      RootOnShortCycle (G.induce (rootedBall G o m₀)) ⟨o, by simp [rootedBall]⟩ m₀ := by
  let f := SimpleGraph.Embedding.induce (G := G) (rootedBall G o m₀)
  refine ⟨?_, rootOnShortCycle_map f⟩
  rintro ⟨a, c, cycle, len, mem⟩
  let p := c.rotate mem
  have hp : p.length = c.length := by
    change (c.rotate mem).length = c.length
    rw [Walk.rotate, Walk.length_append, add_comm, ← Walk.length_append, Walk.take_spec]
  have bound : G.edist o o + (p.length : ENat) ≤ (m₀ : ENat) := by
    simp only [SimpleGraph.edist_self, zero_add, hp]
    exact_mod_cast len
  have inBall : o ∈ rootedBall G o m₀ := by simp [rootedBall]
  obtain ⟨q, hq⟩ := walk_in_rootedBall p bound inBall inBall
  have qc : q.IsCycle := (Walk.map_isCycle_iff_of_injective f.toEmbedding.injective).mp
    (hq ▸ (cycle.rotate mem) : (q.map f.toHom).IsCycle)
  have qlen : q.length = p.length := by simpa using congrArg Walk.length hq
  exact ⟨⟨o, inBall⟩, q, qc, (qlen.trans hp).trans_le len, q.start_mem_support⟩

/-- The radius-`m₀` types in which the root lies on a cycle of length at most `m₀`. -/
noncomputable def shortCycleTypes (D m₀ : ℕ) :
    Finset (RootedGraphType (rootedBallBound D m₀)) :=
  univ.filter fun a ↦ RootOnShortCycle (rootedTypeRepresentative a).2.1
    (rootedTypeRepresentative a).2.2 m₀

private theorem shortCycleType_iff {V : Type*} {D m₀ : ℕ} (G : SimpleGraph V) (o : V)
    (a : BallAt D m₀)
    (iso : RootedGraphIso (rootedTypeRepresentative a).2.1 (rootedTypeRepresentative a).2.2
      (G.induce (rootedBall G o m₀)) ⟨o, by simp [rootedBall]⟩) :
    a ∈ shortCycleTypes D m₀ ↔ RootOnShortCycle G o m₀ := by
  simpa only [shortCycleTypes, mem_filter, mem_univ, true_and] using
    (rootOnShortCycle_iso_iff (m₀ := m₀) iso).trans (rootOnShortCycle_iff_rootedBall G o m₀).symm

/-- The ball-law mass of the short-cycle types is exactly the original fraction
of vertices lying on short cycles. -/
theorem uniformRootBallMass_shortCycle_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D : ℕ} (cap : ∀ v, G.degree v ≤ D) (m₀ : ℕ) :
    (∑ a ∈ shortCycleTypes D m₀, uniformRootBallMass G cap m₀ a) =
      (({o | RootOnShortCycle G o m₀} : Set V).ncard : ℝ) / Fintype.card V := by
  classical
  let A := shortCycleTypes D m₀
  have mem (o : V) : rootedBallType G cap o m₀ ∈ A ↔ RootOnShortCycle G o m₀ := by
    obtain ⟨e, he⟩ := representative_ball_iso G cap o m₀ rfl
    exact shortCycleType_iff G o _ ⟨e.symm, by rw [← he, RelIso.symm_apply_apply]⟩
  change (∑ a ∈ A, uniformRootBallMass G cap m₀ a) = _
  unfold uniformRootBallMass
  rw [sum_comm (s := A)]
  simp_rw [sum_ite_eq, mem]
  rw [← sum_filter]
  have eq : (univ.filter (fun o ↦ RootOnShortCycle G o m₀)) =
      ({o | RootOnShortCycle G o m₀} : Set V).toFinset := by
    ext o
    simp
  rw [eq, sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', div_eq_mul_inv]

/-- The short-cycle vertex density lower bound passes to the probability that the
root of the random limit itself lies on a short cycle. The event agrees almost
surely with a measurable union of radius-`m₀` ball-type events. -/
theorem shortCycle_density_le_random_rooted_limit {n : ℕ → ℕ}
    [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    {D m₀ : ℕ} (cap : ∀ i v, (H i).degree v ≤ D) (η : ℝ)
    (density : ∀ i, η * n i ≤
      ({o | RootOnShortCycle (H i) o m₀} : Set (Fin (n i))).ncard)
    (μ : Measure (RootedBallProfile D)) [IsProbabilityMeasure μ]
    (sample : RootedBallProfile D → RootedLimitSample)
    (marginal : ∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
      Tendsto (fun i ↦ uniformRootBallMass (H i) (cap i) r a) atTop
        (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) :
    NullMeasurableSet {x | RootOnShortCycle (sample x).graph (sample x).root m₀} μ ∧
      η ≤ (μ {x | RootOnShortCycle (sample x).graph (sample x).root m₀}).toReal := by
  classical
  let E (a : BallAt D m₀) : Set (RootedBallProfile D) := {x | (sample x).hasBallType m₀ a}
  let A := shortCycleTypes D m₀
  let U := ⋃ a ∈ A, E a
  let S := {x | RootOnShortCycle (sample x).graph (sample x).root m₀}
  have hm : MeasurableSet U :=
    A.finite_toSet.measurableSet_biUnion (fun a _ ↦ (marginal m₀ a).1)
  have eq : S =ᵐ[μ] U := by
    filter_upwards [ae_rootedLocallyConverges_of_ball_marginals H cap μ sample marginal] with x hx
    obtain ⟨root, loc⟩ := hx
    obtain ⟨N, matchBall⟩ := loc m₀
    obtain ⟨e, he⟩ := matchBall N le_rfl
    let a := rootedBallType (H N) (cap N) (root N) m₀
    obtain ⟨f, hf⟩ := representative_ball_iso (H N) (cap N) (root N) m₀ (a := a) rfl
    have has : (sample x).hasBallType m₀ a := by
      refine ⟨e.symm.comp f.symm, ?_⟩
      change e.symm (f.symm _) = _
      rw [← hf, RelIso.symm_apply_apply]
      exact e.toEquiv.symm_apply_eq.mpr (Subtype.ext he.symm)
    apply propext
    change RootOnShortCycle (sample x).graph (sample x).root m₀ ↔ x ∈ U
    constructor
    · intro h
      exact Set.mem_iUnion₂.mpr ⟨a, (shortCycleType_iff _ _ a has).mpr h, has⟩
    · intro h
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp h
      exact (shortCycleType_iff _ _ b hxb).mp hb
  change NullMeasurableSet S μ ∧ η ≤ (μ S).toReal
  refine ⟨hm.nullMeasurableSet.congr eq.symm, ?_⟩
  rw [measure_congr eq]
  have dis : (↑A : Set (BallAt D m₀)).PairwiseDisjoint E := by
    intro a _ b _ ne
    exact Set.disjoint_left.mpr (fun x ha hb ↦ ne (RootedLimitSample.ballType_unique _ ha hb))
  change η ≤ (μ (⋃ a ∈ A, E a)).toReal
  rw [measure_biUnion_finset dis (fun a _ ↦ (marginal m₀ a).1),
    ENNReal.toReal_sum (fun a _ ↦ measure_ne_top μ _)]
  apply ge_of_tendsto (tendsto_finset_sum A (fun a _ ↦ (marginal m₀ a).2))
  refine Eventually.of_forall fun i ↦ ?_
  rw [uniformRootBallMass_shortCycle_eq]
  have pos : 0 < (Fintype.card (Fin (n i)) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ pos).mpr (by simpa only [Fintype.card_fin] using density i)

/-- The same random limit of eligible graphs satisfies the heat-kernel and
finite-shore conclusions and inherits the degree and short-cycle probability bounds. -/
theorem exists_random_eligible_limit {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hpos : 0 < h) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D))
      (sample : RootedBallProfile D → RootedLimitSample),
      StrictMono f ∧ IsProbabilityMeasure μ ∧
        (∃ cap : ∀ i v, (H i).degree v ≤ D,
          ∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
            Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
              (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) ∧
        (∀ᵐ x ∂μ, ∃ root : ∀ i, Fin (n (f i)),
          RootedLocallyConverges (sample x).graph (sample x).root (fun i ↦ H (f i)) root ∧
          NoFiniteShore (sample x).graph 1 ∧
           ∃ localFinite : ∀ u, Fintype ((sample x).graph.neighborSet u),
             letI := localFinite
             (∀ u, 3 ≤ (sample x).graph.degree u ∧ (sample x).graph.degree u ≤ D) ∧
             ∀ (t : ℕ) u v,
              localWalkMean (lazySuccessors (sample x).graph) (localLazyKernel (sample x).graph D)
                t u (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ mixingRate D h ^ t) ∧
        NullMeasurableSet {x | RootOnShortCycle (sample x).graph (sample x).root m₀} μ ∧
        η ≤ (μ {x | RootOnShortCycle (sample x).graph (sample x).root m₀}).toReal := by
  have bounds (i : ℕ) (v : Fin (n i)) : 3 ≤ (H i).degree v ∧ (H i).degree v ≤ D := by
    rw [← (H i).card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact (eligible i).2.2.2.1 v
  have cap (i : ℕ) (v : Fin (n i)) : (H i).degree v ≤ D := (bounds i v).2
  have positive : 0 < D := by
    have d := (eligible 0).2.2.2.1 (Classical.arbitrary (Fin (n 0)))
    omega
  have expands (i : ℕ) (S : Finset (Fin (n i))) (small : 2 * S.card ≤ n i) :
      h * (S.card : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard := by
    simpa only [Set.ncard_coe_finset] using
      (eligible i).2.2.2.2.1 (S : Set (Fin (n i)))
        (by simpa only [Set.ncard_coe_finset] using small)
  obtain ⟨f, μ, sample, mono, prob, marginal, properties⟩ :=
    exists_random_expander_limit H positive hpos cap orders expands
      (fun i ↦ (eligible i).2.1) (fun i ↦ (eligible i).2.2.1)
  letI := prob
  refine ⟨f, μ, sample, mono, prob, ⟨cap, marginal⟩, ?_,
    shortCycle_density_le_random_rooted_limit (fun i ↦ H (f i)) (fun i ↦ cap (f i)) η
      (fun i ↦ (eligible (f i)).2.2.2.2.2) μ sample marginal⟩
  filter_upwards [properties] with x hx
  obtain ⟨root, loc, shore, localFinite, heat⟩ := hx
  letI := localFinite
  exact ⟨root, loc, shore, localFinite,
    loc.degree_bounds _ _ root (sample x).connected (fun i ↦ bounds (f i)), heat⟩

end Erdos64.ExpanderExactCycles
