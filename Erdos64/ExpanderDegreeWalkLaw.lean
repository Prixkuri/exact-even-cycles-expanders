import Erdos64.ExpanderDegreeReturns

namespace Erdos64.ExpanderDegreeMoments
open MeasureTheory ProbabilityTheory Preorder MeasurableEquiv SimpleGraph Finset ExpanderExactCycles
open scoped Classical ENNReal
variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

abbrev WalkPrefix (V : Type*) (a : ℕ) := Iic a → V
private abbrev lastV (a : ℕ) (x : WalkPrefix V a) := x ⟨a,mem_Iic.mpr le_rfl⟩

noncomputable def halfStepMeasure (u : V) : Measure V :=
  ∑ v ∈ lazySuccessors G u, ENNReal.ofReal (localHalfLazy G u v) • Measure.dirac v

noncomputable def halfStepKernel (a : ℕ) : Kernel (WalkPrefix V a) V where
  toFun x := halfStepMeasure G (lastV a x)
  measurable' := measurable_of_countable _

private theorem step_markov (pos : ∀ v, 0 < G.degree v) (a : ℕ) :
    IsMarkovKernel (halfStepKernel G a) := by
  constructor
  intro x
  constructor
  change halfStepMeasure G _ Set.univ = 1
  simp only [halfStepMeasure,Measure.finset_sum_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ localHalfLazy_nonneg G _ v), localHalfLazy_row G pos,
    ENNReal.ofReal_one]

variable [Fact (∀ v, 0 < G.degree v)]
local instance (a : ℕ) : IsMarkovKernel (halfStepKernel G a) := step_markov G Fact.out a

noncomputable def halfPathMeasure (u : V) : Measure (ℕ → V) :=
  Kernel.traj (X := fun _ ↦ V) (halfStepKernel G) 0 (fun _ ↦ u)

theorem halfPath_probability (u : V) :
    IsProbabilityMeasure (halfPathMeasure G u) := by

  unfold halfPathMeasure
  infer_instance

private def segment (a : ℕ) : ℕ → (ℕ → V) → List V
  | 0,z => [z a]
  | n+1,z => z a :: segment (a+1) n z

private theorem segment_measurable (a n : ℕ) (f : List V → ℝ≥0∞) :
    Measurable (fun z ↦ f (segment a n z)) := by
  let g (x : Fin (n+1) → V) := f (List.ofFn x)
  have eq (a n : ℕ) (z : ℕ → V) : segment a n z = List.ofFn (fun j : Fin (n+1) ↦ z (a+j.val)) := by
    induction n generalizing a with
    | zero => simp [segment,List.ofFn_succ]
    | succ n ih =>
      rw [segment,List.ofFn_succ,ih]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Fin.succ]
  simp_rw [eq]
  exact (measurable_of_countable g).comp (measurable_pi_lambda _ (fun j ↦ measurable_pi_apply _))

private theorem traj_fixed (a : ℕ) (x : WalkPrefix V a) :
    ∀ᵐ z ∂Kernel.traj (X := fun _ ↦ V) (halfStepKernel G) a x, frestrictLe a z = x := by

  apply ae_of_ae_map (p := fun y : WalkPrefix V a ↦ y = x) (measurable_frestrictLe (X := fun _ : ℕ ↦ V) a).aemeasurable
  rw [Kernel.traj_map_frestrictLe_apply (X := fun _ ↦ V) (κ := halfStepKernel G) a a x,Kernel.partialTraj_self,Kernel.id_apply]
  simp

private theorem mean_nonneg (n : ℕ) (u : V) (f : List V → ℝ) (hf : ∀ l, 0 ≤ f l) :
    0 ≤ localWalkMean (lazySuccessors G) (localHalfLazy G) n u f := by
  induction n generalizing u f with
  | zero => exact hf _
  | succ n ih => exact sum_nonneg (fun v _ ↦ mul_nonneg (localHalfLazy_nonneg G u v) (ih _ _ (fun l ↦ hf _)))

private theorem segment_integral (a n : ℕ) (x : WalkPrefix V a) (f : List V → ℝ) (hf : ∀ l, 0 ≤ f l) :
    ∫⁻ z, ENNReal.ofReal (f (segment a n z)) ∂Kernel.traj (X := fun _ ↦ V) (halfStepKernel G) a x =
      ENNReal.ofReal (localWalkMean (lazySuccessors G) (localHalfLazy G) n (lastV a x) f) := by
  induction n generalizing a x f with
  | zero =>
    change (∫⁻ z : ℕ → V, ENNReal.ofReal (f [z a]) ∂Kernel.traj (X := fun _ ↦ V) (halfStepKernel G) a x) = _
    calc
      _ = ∫⁻ _, ENNReal.ofReal (f [lastV a x]) ∂Kernel.traj (X := fun _ ↦ V) (halfStepKernel G) a x := by
        apply lintegral_congr_ae
        filter_upwards [traj_fixed G a x] with z hz
        rw [show z a = lastV a x from congrFun hz ⟨a,mem_Iic.mpr le_rfl⟩]
      _ = _ := by simp [localWalkMean]
  | succ n ih =>
    rw [← Kernel.traj_comp_partialTraj (Nat.le_succ a),Kernel.lintegral_comp _ _ _
      (segment_measurable a (n+1) (fun l ↦ ENNReal.ofReal (f l)))]
    let g (y : WalkPrefix V (a+1)) := ENNReal.ofReal (localWalkMean (lazySuccessors G) (localHalfLazy G)
      n (lastV (a+1) y) (fun l ↦ f (y ⟨a,mem_Iic.mpr (Nat.le_succ a)⟩ :: l)))
    have inner (y : WalkPrefix V (a+1)) :
        ∫⁻ z, ENNReal.ofReal (f (segment a (n+1) z)) ∂Kernel.traj (X := fun _ ↦ V) (halfStepKernel G) (a+1) y = g y := by
      dsimp only [g]
      rw [← ih (a+1) y (fun l ↦ f (y ⟨a,mem_Iic.mpr (Nat.le_succ a)⟩ :: l)) (fun _ ↦ hf _)]
      apply lintegral_congr_ae
      filter_upwards [traj_fixed G (a+1) y] with z hz
      simp only [segment]
      rw [show z a = y ⟨a,mem_Iic.mpr (Nat.le_succ a)⟩ from congrFun hz ⟨a,mem_Iic.mpr (Nat.le_succ a)⟩]
    simp_rw [inner]
    rw [Kernel.partialTraj_succ_self,Kernel.lintegral_map,Kernel.lintegral_id_prod,Kernel.lintegral_map]
    · change (∫⁻ b, g (_root_.IicProdIoc (X := fun _ ↦ V) a (a+1) (x,piSingleton (X := fun _ ↦ V) a b)) ∂halfStepMeasure G (lastV a x)) = _
      simp only [g,lastV,IicProdIoc_def,piSingleton,coe_mk,Equiv.coe_fn_mk,
        _root_.le_refl,dif_pos,Nat.not_succ_le_self,dif_neg,halfStepMeasure,lintegral_finset_sum_measure,
        lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
      rw [localWalkMean,ENNReal.ofReal_sum_of_nonneg]
      · apply sum_congr rfl
        intro b _
        rw [ENNReal.ofReal_mul (localHalfLazy_nonneg G _ _)]
        simp
      · intro b _
        exact mul_nonneg (localHalfLazy_nonneg G _ _) (mean_nonneg G _ _ _ (fun _ ↦ hf _))
    all_goals first | fun_prop | exact measurable_of_countable _

private theorem mem_segment (a n : ℕ) (z : ℕ → V) (v : V) :
    v ∈ segment a n z ↔ ∃ j ≤ n, z (a+j) = v := by
  induction n generalizing a with
  | zero => simp [segment,eq_comm]
  | succ n ih =>
    rw [segment,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨j,hj,hv⟩)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨j+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv⟩
    · rintro ⟨j,hj,hv⟩
      cases j with
      | zero => exact Or.inl (by simpa using hv.symm)
      | succ j => exact Or.inr ⟨j,by omega,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv⟩

def AvoidThrough (A : Finset V) (n : ℕ) : Set (ℕ → V) := {z | ∀ i < n, z (i+1) ∉ A}

private theorem window_iff (A : Finset V) (n : ℕ) (z : ℕ → V) :
    z ∈ AvoidThrough A n ↔ ∀ v ∈ (segment 0 n z).tail, v ∉ A := by
  cases n with
  | zero => simp [AvoidThrough,segment]
  | succ n =>
    simp only [AvoidThrough,Set.mem_setOf_eq,segment,List.tail_cons,mem_segment]
    constructor
    · rintro ok v ⟨j,hj,rfl⟩
      simpa [Nat.add_comm] using ok j (by omega)
    · intro ok j hj
      exact ok _ ⟨j,by omega,by simp [Nat.add_comm]⟩

private theorem measurable_avoid (A : Finset V) (n : ℕ) : MeasurableSet (AvoidThrough A n) := by
  unfold AvoidThrough
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun i : ℕ ↦ MeasurableSet.iInter (fun _ : i < n ↦
    (measurable_pi_apply (X := fun _ : ℕ ↦ V) (i+1)) A.finite_toSet.measurableSet.compl))

theorem halfPath_avoidThrough (A : Finset V) (u : V) (n : ℕ) :
    halfPathMeasure G u (AvoidThrough A n) = ENNReal.ofReal (halfAvoid G A u n) := by
  rw [← lintegral_indicator_one (measurable_avoid A n)]
  let f (l : List V) := eventIndicator (∀ v ∈ l.tail, v ∉ A)
  have eq (z : ℕ → V) : (AvoidThrough A n).indicator 1 z = ENNReal.ofReal (f (segment 0 n z)) := by
    by_cases h : z ∈ AvoidThrough A n
    · rw [Set.indicator_of_mem h]; simp only [f,eventIndicator,if_pos ((window_iff A n z).mp h),ENNReal.ofReal_one,Pi.one_apply]
    · rw [Set.indicator_of_notMem h]; simp only [f,eventIndicator,if_neg (mt (window_iff A n z).mpr h),ENNReal.ofReal_zero]
  simp_rw [eq]
  apply segment_integral G 0 n (fun _ ↦ u) f
  intro l
  simp [f,eventIndicator,apply_ite]

theorem halfPath_escape_forever (A : Finset V) (u : V) {ε : ℝ}
    (bound : ∀ n, ε ≤ halfAvoid G A u n) :
    ENNReal.ofReal ε ≤ halfPathMeasure G u {z | ∀ i, z (i+1) ∉ A} := by
  letI := halfPath_probability G u
  have eq : {z : ℕ → V | ∀ i, z (i+1) ∉ A} = ⋂ n, AvoidThrough A n := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iInter,AvoidThrough]
    exact ⟨fun h _ i _ ↦ h i,fun h i ↦ h (i+1) i (by omega)⟩
  have anti : Antitone (AvoidThrough A) := fun _ _ le _ ok i hi ↦ ok i (hi.trans_le le)
  rw [eq,anti.measure_iInter (fun n ↦ (measurable_avoid A n).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  exact le_iInf (fun n ↦ (ENNReal.ofReal_le_ofReal (bound n)).trans_eq (halfPath_avoidThrough G A u n).symm)

theorem halfPath_positive_escape (A : Finset V) (u : V) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) v w, localWalkMean (lazySuccessors G) (localHalfLazy G) t v
      (fun xs ↦ eventIndicator (xs[t]? = some w)) ≤ ρ^t * Real.sqrt ((G.degree w : ℝ)/G.degree v))
    (many : Set.Infinite {v | ∃ p : G.Walk u v, ∀ z ∈ p.support.tail, z ∉ A}) :
    0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ A} := by
  obtain ⟨ε,hε,bound⟩ := positive_half_escape G Fact.out hn hlt heat A u many
  exact (ENNReal.ofReal_pos.mpr hε).trans_le (halfPath_escape_forever G A u bound)

open private finite_rootedBall from Erdos64.ExpanderEscapeArcs

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Fact (∀ v, 0 < G.degree v)] in
theorem countable_of_connected_locally_finite (o : V) (conn : G.Connected) : Countable V := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n : ℕ ↦ (finite_rootedBall G o n).countable)).mono
  intro v _
  obtain ⟨p⟩ := conn o v
  exact Set.mem_iUnion.mpr ⟨p.length,p.edist_le⟩

end Erdos64.ExpanderDegreeMoments
