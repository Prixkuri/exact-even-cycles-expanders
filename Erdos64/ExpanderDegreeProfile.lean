import Erdos64.ExpanderDegreeBallSampling
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

namespace Erdos64.ExpanderDegreeMoments
open MeasureTheory ProbabilityTheory Preorder Function
open scoped Classical ENNReal

instance : MeasurableSpace FiniteRootType := ⊤
instance : MeasurableSingletonClass FiniteRootType := ⟨fun _ ↦ trivial⟩

namespace DegreeBallLaw
variable (L : DegreeBallLaw)

abbrev Prefix (n : ℕ) := Finset.Iic n → FiniteRootType

noncomputable def extensionKernel (n : ℕ) : Kernel (Prefix n) FiniteRootType where
  toFun x := (L.extend n (x ⟨n,Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
  measurable' := (measurable_of_countable (fun a ↦ (L.extend n a).toMeasure)).comp (measurable_pi_apply _)

instance (n : ℕ) : IsMarkovKernel (L.extensionKernel n) := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

noncomputable def initialPrefix : PMF (Prefix 0) := (L.marginal 0).map (fun a _ ↦ a)

noncomputable def profileMeasure : Measure (ℕ → FiniteRootType) :=
  Kernel.traj (X := fun _ ↦ FiniteRootType) L.extensionKernel 0 ∘ₘ L.initialPrefix.toMeasure

instance : IsProbabilityMeasure L.profileMeasure := by unfold profileMeasure; infer_instance

theorem profile_prefix (n : ℕ) : L.profileMeasure.map (frestrictLe (π := fun _ ↦ FiniteRootType) n) =
    Kernel.partialTraj (X := fun _ ↦ FiniteRootType) L.extensionKernel 0 n ∘ₘ L.initialPrefix.toMeasure := by
  rw [profileMeasure,Measure.map_comp _ _ (measurable_frestrictLe _),Kernel.traj_map_frestrictLe]

end DegreeBallLaw
/-- Positive limiting mass supplies actual roots in every sufficiently late
graph of the chosen subsequence. -/
theorem eventually_realized {n : ℕ → ℕ} (G : ∀ i,SimpleGraph (Fin (n i)))
    {r : ℕ} {a : FiniteRootType} {p : ℝ} (hp : 0 < p)
    (lim : Filter.Tendsto (fun i ↦ ballMass (G i) r a) Filter.atTop (nhds p)) :
    ∀ᶠ i in Filter.atTop,∃ x,ballCode (G i) x r = a := by
  filter_upwards [lim.eventually_const_lt hp] with i h
  by_contra! miss
  have zero : ballMass (G i) r a = 0 := Finset.sum_eq_zero (fun x _ ↦ if_neg (miss x))
  linarith

end Erdos64.ExpanderDegreeMoments

