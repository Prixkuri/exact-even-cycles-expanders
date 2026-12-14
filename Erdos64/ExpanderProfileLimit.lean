import Erdos64.ExpanderProfileMixing
import Erdos64.ExpanderRandomRootedLimit
import Erdos64.ExpanderHeatTails

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology MeasureTheory
open scoped Classical

/-- A graph-order error tending to zero disappears under rooted local
convergence. The time envelope may be any fixed function of time. -/
theorem RootedLocallyConverges.heatKernel_le_of_envelope
    {V : Type*} {W : ℕ → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V}
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] (root : ∀ i, W i)
    (converges : RootedLocallyConverges G o H root) (connected : G.Connected)
    {D : ℕ} {error envelope : ℕ → ℝ} (vanishes : Tendsto error atTop (𝓝 0))
    (heat : ∀ i t x y, (lazyKernel (H i) D ^ t) x y ≤ error i + envelope t)
    (t : ℕ) (u v : V) :
    localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t := by
  obtain ⟨p⟩ := connected o u
  obtain ⟨q⟩ := connected o v
  let R := max (p.length + t) q.length
  have room : G.edist o u + (t : ENat) ≤ (R : ENat) := by
    calc
      _ ≤ ((p.length + t : ℕ) : ENat) := by
        simpa only [Nat.cast_add] using add_le_add_right p.edist_le (t : ENat)
      _ ≤ _ := by exact_mod_cast le_max_left (p.length + t) q.length
  have hu : u ∈ rootedBall G o R :=
    (le_add_of_nonneg_right (zero_le (t : ENat))).trans room
  have hv : v ∈ rootedBall G o R := q.edist_le.trans (by
    exact_mod_cast le_max_right (p.length + t) q.length)
  obtain ⟨N, matchBall⟩ := converges R
  have limit : Tendsto (fun i ↦ error i + envelope t) atTop (𝓝 (envelope t)) := by
    simpa only [zero_add] using vanishes.add (tendsto_const_nhds (x := envelope t))
  apply ge_of_tendsto limit
  filter_upwards [eventually_ge_atTop N] with i hi
  obtain ⟨e, he⟩ := matchBall i hi
  rw [localWalkMean_vertex_eq_power_of_rootedBallIso G (H i) e he D t
    ⟨u, hu⟩ ⟨v, hv⟩ room]
  exact heat i t _ _

/-- The finite power-profile estimate passes to the rooted limit at each
fixed time, with the same constants and without the finite-order term. -/
theorem RootedLocallyConverges.power_profile_heatKernel_le
    {V : Type*} {W : ℕ → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V}
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] (root : ∀ i, W i)
    (converges : RootedLocallyConverges G o H root) (connected : G.Connected)
    (orders : Tendsto (fun i ↦ Fintype.card (W i)) atTop atTop)
    {D : ℕ} {κ δ : ℝ} (kp : 0 < κ) (δp : 0 < δ) (δl : 2*δ ≤ 1) (dp : 0 < D)
    (cap : ∀ i u,(H i).degree u ≤ D)
    (profiles : ∀ i, EdgeExpansionProfile (H i) (powerExpansionProfile κ δ))
    (t : ℕ) (u v : V) :
    let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
    localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤
        (1+(2*δ)*γ*(t/2 : ℕ))^(-1/(2*δ)) := by
  intro γ
  have inv : Tendsto (fun i ↦ ((Fintype.card (W i) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp orders)
  have vanish : Tendsto (fun i ↦ 10/(Fintype.card (W i) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul 10
  exact converges.heatKernel_le_of_envelope G H root connected vanish
    (fun i s x y ↦ power_profile_heat_bound (H i) kp δp δl dp (cap i) (profiles i) x y s) t u v

/-- Along a common subsequence, the rooted limit inherits the time envelope,
the degree bounds and the positive mass of roots on short cycles. The
absence of a finite shore behind one vertex uses only two-connectivity. -/
theorem exists_random_eligible_limit_with_heat_envelope
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {η : ℝ}
    (cap : ∀ i u, (H i).degree u ≤ D) (minimum : ∀ i u, 3 ≤ (H i).degree u)
    (orders : Tendsto n atTop atTop)
    (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (density : ∀ i, η * n i ≤
      ({u | RootOnShortCycle (H i) u m₀} : Set (Fin (n i))).ncard)
    {error envelope : ℕ → ℝ} (vanishes : Tendsto error atTop (𝓝 0))
    (heat : ∀ i t u v, (lazyKernel (H i) D ^ t) u v ≤ error i + envelope t) :
    ∃ (f : ℕ → ℕ) (μ : Measure (RootedBallProfile D))
      (sample : RootedBallProfile D → RootedLimitSample),
      StrictMono f ∧ IsProbabilityMeasure μ ∧
        (∀ r a, MeasurableSet {x | (sample x).hasBallType r a} ∧
          Tendsto (fun i ↦ uniformRootBallMass (H (f i)) (cap (f i)) r a) atTop
            (𝓝 (μ {x | (sample x).hasBallType r a}).toReal)) ∧
        (∀ᵐ x ∂μ, ∃ root : ∀ i, Fin (n (f i)),
          RootedLocallyConverges (sample x).graph (sample x).root (fun i ↦ H (f i)) root ∧
          NoFiniteShore (sample x).graph 1 ∧
          ∃ localFinite : ∀ u, Fintype ((sample x).graph.neighborSet u),
            letI := localFinite
            (∀ u, 3 ≤ (sample x).graph.degree u ∧ (sample x).graph.degree u ≤ D) ∧
            ∀ t u v, localWalkMean (lazySuccessors (sample x).graph)
              (localLazyKernel (sample x).graph D) t u
              (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ envelope t) ∧
        NullMeasurableSet {x | RootOnShortCycle (sample x).graph (sample x).root m₀} μ ∧
        η ≤ (μ {x | RootOnShortCycle (sample x).graph (sample x).root m₀}).toReal := by
  obtain ⟨f, μ, sample, mono, prob, marginal, approximate⟩ :=
    exists_random_rooted_limit_with_local_approximation H cap
  letI := prob
  have growth : Tendsto (fun i ↦ Fintype.card (Fin (n (f i)))) atTop atTop := by
    simpa only [Fintype.card_fin] using orders.comp mono.tendsto_atTop
  refine ⟨f, μ, sample, mono, prob, marginal, ?_,
    shortCycle_density_le_random_rooted_limit (fun i ↦ H (f i)) (fun i ↦ cap (f i)) η
      (fun i ↦ density (f i)) μ sample marginal⟩
  filter_upwards [approximate] with x hx
  obtain ⟨root, loc⟩ := hx
  letI finiteNeighbors (u : (sample x).vertices) :
      Finite ((sample x).graph.neighborSet u) :=
    loc.finite_neighborSet _ _ root (sample x).connected u
  letI localFinite (u : (sample x).vertices) :
      Fintype ((sample x).graph.neighborSet u) := Fintype.ofFinite _
  refine ⟨root, loc, loc.noFiniteShore_one _ _ root (sample x).connected growth
    (fun i ↦ conn (f i)) (fun i ↦ deleted (f i)), localFinite, ?_, ?_⟩
  · exact loc.degree_bounds _ _ root (sample x).connected
      (fun i u ↦ ⟨minimum (f i) u, cap (f i) u⟩)
  · exact loc.heatKernel_le_of_envelope _ _ root (sample x).connected
      (vanishes.comp mono.tendsto_atTop) (fun i ↦ heat (f i))

/-- At dimension greater than four, each connected rooted limit of the
power-profile graphs satisfies all three escape estimates. -/
theorem RootedLocallyConverges.power_profile_walkTailControl
    {V : Type*} {W : ℕ → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V}
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj] (root : ∀ i, W i)
    (converges : RootedLocallyConverges G o H root) (connected : G.Connected)
    (orders : Tendsto (fun i ↦ Fintype.card (W i)) atTop atTop)
    {D : ℕ} {κ δ : ℝ} (kp : 0 < κ) (δp : 0 < δ) (dim : 4*δ < 1) (dp : 0 < D)
    (cap : ∀ i u, (H i).degree u ≤ D)
    (profiles : ∀ i, EdgeExpansionProfile (H i) (powerExpansionProfile κ δ)) :
    WalkTailControl G D := by
  let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
  let e := 2*δ
  let envelope (t : ℕ) := (1+e*γ*(t/2 : ℕ))^(-1/e)
  have ep : 0 < e := by dsimp [e]; positivity
  have γp : 0 < γ := by dsimp [γ]; positivity
  have large : 2 < 1/e := (lt_div_iff₀ ep).mpr (by dsimp [e]; linarith)
  have summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t) := by
    simpa only [envelope, neg_div] using power_profile_heat_tail_summable (mul_pos ep γp) large
  have limitCap (u : V) : G.degree u ≤ D :=
    (converges.degree_bounds G H root connected (d := 0) (fun i v ↦ ⟨Nat.zero_le _,cap i v⟩) u).2
  exact WalkTailControl.of_summable G connected dp limitCap (fun t ↦ by dsimp [envelope]; positivity)
    summable (converges.power_profile_heatKernel_le G H root connected orders kp δp (by linarith)
      dp cap profiles)

end Erdos64.ExpanderExactCycles
