import Erdos64.ExpanderDegreeProfile
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

namespace Erdos64.ExpanderDegreeMoments.DegreeBallLaw
open MeasureTheory ProbabilityTheory Preorder Function MeasurableEquiv
open scoped Classical ENNReal
variable (L : DegreeBallLaw)

private abbrev lastCoord (n : ℕ) (x : Prefix n) := x ⟨n, Finset.mem_Iic.mpr le_rfl⟩

private theorem step_integral (n : ℕ) (x : Prefix n) (f : FiniteRootType → FiniteRootType → ℝ≥0∞) :
    ∫⁻ z, f (z ⟨n, Finset.mem_Iic.mpr (Nat.le_succ n)⟩) (lastCoord (n+1) z)
      ∂Kernel.partialTraj (X := fun _ ↦ FiniteRootType) L.extensionKernel n (n+1) x =
      ∫⁻ b, f (lastCoord n x) b ∂(L.extend n (lastCoord n x)).toMeasure := by
  rw [Kernel.partialTraj_succ_self, Kernel.lintegral_map, Kernel.lintegral_id_prod, Kernel.lintegral_map]
  · congrm ∫⁻ b, f ?_ ?_ ∂_
    · simp [IicProdIoc_def]
    · simp [IicProdIoc_def, piSingleton]
  all_goals fun_prop

theorem profile_pair_integral (n : ℕ) (f : FiniteRootType → FiniteRootType → ℝ≥0∞) :
    ∫⁻ z, f (z n) (z (n+1)) ∂L.profileMeasure =
      ∫⁻ z, (∫⁻ b, f (z n) b ∂(L.extend n (z n)).toMeasure) ∂L.profileMeasure := by
  let g (x : Prefix (n+1)) := f (x ⟨n, Finset.mem_Iic.mpr (Nat.le_succ n)⟩) (lastCoord (n+1) x)
  let h (x : Prefix n) := ∫⁻ b, f (lastCoord n x) b ∂(L.extend n (lastCoord n x)).toMeasure
  change (∫⁻ z, g (frestrictLe (n+1) z) ∂L.profileMeasure) =
    ∫⁻ z, h (frestrictLe n z) ∂L.profileMeasure
  have mg : Measurable g := measurable_of_countable _
  have mh : Measurable h := measurable_of_countable _
  rw [← lintegral_map mg (measurable_frestrictLe _), ← lintegral_map mh (measurable_frestrictLe _),
    L.profile_prefix, L.profile_prefix, Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
    ← Measure.comp_assoc, Measure.lintegral_bind (Kernel.aemeasurable _) mg.aemeasurable]
  exact lintegral_congr (fun x ↦ L.step_integral n x f)

theorem profile_coordinate_integral (n : ℕ) (f : FiniteRootType → ℝ≥0∞) :
    ∫⁻ z, f (z n) ∂L.profileMeasure = ∫⁻ a, f a ∂(L.marginal n).toMeasure := by
  induction n generalizing f with
  | zero =>
    let g (x : Prefix 0) := f (lastCoord 0 x)
    change (∫⁻ z, g (frestrictLe 0 z) ∂L.profileMeasure) = _
    rw [← lintegral_map (measurable_of_countable g) (measurable_frestrictLe _),
      L.profile_prefix, Kernel.partialTraj_self, Measure.id_comp, initialPrefix,
      ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      lintegral_map (measurable_of_countable g) (measurable_of_countable _)]
  | succ n ih =>
    rw [L.profile_pair_integral n (fun _ b ↦ f b), ih (fun a ↦ ∫⁻ b, f b ∂(L.extend n a).toMeasure),
      lintegral_countable', lintegral_countable' f]
    simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton]
    simp only [lintegral_countable' f, PMF.toMeasure_apply_singleton, measurableSet_singleton]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro b
    simp_rw [mul_assoc, mul_comm (L.extend n _ b), ENNReal.tsum_mul_left]
    rw [← PMF.bind_apply, L.bind_extend]

theorem profile_ae_compatible :
    ∀ᵐ z ∂L.profileMeasure, ∀ n, restrictCode n (z (n+1)) = z n := by
  apply ae_all_iff.mpr
  intro n
  classical
  let bad (a b : FiniteRootType) : ℝ≥0∞ := if restrictCode n b = a then 0 else 1
  have zero : ∫⁻ z, bad (z n) (z (n+1)) ∂L.profileMeasure = 0 := by
    rw [L.profile_pair_integral, L.profile_coordinate_integral n
      (fun a ↦ ∫⁻ b, bad a b ∂(L.extend n a).toMeasure), lintegral_countable']
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_cases ha : L.marginal n a = 0
    · simp [ha]
    · apply mul_eq_zero_of_left
      rw [lintegral_countable']
      apply ENNReal.tsum_eq_zero.mpr
      intro b
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      by_cases hb : L.extend n a b = 0
      · simp [hb]
      · have e := L.restrict_of_supported_extension ((PMF.mem_support_iff _ _).mpr ha)
            ((PMF.mem_support_iff _ _).mpr hb)
        simp [bad,e]
  have mb : Measurable (Function.uncurry bad) := measurable_of_countable _
  have mz : Measurable (fun z : ℕ → FiniteRootType ↦ bad (z n) (z (n+1))) := mb.comp (f := fun z : ℕ → FiniteRootType ↦ (z n,z (n+1))) ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1)))
  have ae := (lintegral_eq_zero_iff mz).mp zero
  filter_upwards [ae] with z hz
  by_contra ne
  simpa [Function.comp_def,Function.uncurry,bad,ne] using hz

end Erdos64.ExpanderDegreeMoments.DegreeBallLaw


