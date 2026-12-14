import Erdos64.ExpanderDegreeMeetingLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph Finset ExpanderExactCycles MeasureTheory Filter Topology
open scoped Classical ENNReal
open private segment segment_integral from Erdos64.ExpanderDegreeWalkLaw
open private half_mean_nonneg from Erdos64.ExpanderDegreeMeetingLimit

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

private noncomputable def meetTest (s t : ℕ) (xs ys : List V) := eventIndicator
  (∃ z, xs[s]? = some z ∧ ys[t]? = some z)

private theorem meet_nn (s t : ℕ) (xs ys : List V) : 0 ≤ meetTest s t xs ys := by
  unfold meetTest eventIndicator
  split <;> norm_num

noncomputable def pairMeeting (u v : V) (s t : ℕ) : ℝ :=
  localWalkMean (lazySuccessors G) (localHalfLazy G) s u (fun xs ↦
    localWalkMean (lazySuccessors G) (localHalfLazy G) t v (meetTest s t xs))

theorem pairMeeting_nonneg (u v : V) (s t : ℕ) : 0 ≤ pairMeeting G u v s t :=
  half_mean_nonneg _ _ _ _ (fun _ ↦ half_mean_nonneg _ _ _ _ (meet_nn _ _ _))

private theorem pairMeeting_step (u v : V) (s t : ℕ) :
    pairMeeting G u v (s+1) t =
      ∑ w ∈ lazySuccessors G u, localHalfLazy G u w * pairMeeting G w v s t := by
  rfl

private theorem segment_last (a n : ℕ) (z : ℕ → V) : (segment a n z)[n]? = some (z (a+n)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (segment (a+1) n z)[n]? = some (z (a+(n+1)))
    rw [ih,show a+1+n = a+(n+1) by omega]

section Paths
variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Fact (∀ v, 0 < G.degree v)]

private theorem measurable_meeting (s t : ℕ) :
    MeasurableSet {z : (ℕ → V) × (ℕ → V) | z.1 s = z.2 t} := by
  let coord (z : (ℕ → V) × (ℕ → V)) : V × V := (z.1 s,z.2 t)
  have mc : Measurable coord :=
    ((measurable_pi_apply (X := fun _ : ℕ ↦ V) s).comp measurable_fst).prodMk
      ((measurable_pi_apply (X := fun _ : ℕ ↦ V) t).comp measurable_snd)
  change MeasurableSet (coord ⁻¹' {p : V × V | p.1 = p.2})
  exact mc (Set.to_countable _).measurableSet

theorem pairMeeting_measure (u v : V) (s t : ℕ) :
    ((halfPathMeasure G u).prod (halfPathMeasure G v)) {z | z.1 s = z.2 t} =
      ENNReal.ofReal (pairMeeting G u v s t) := by
  letI := halfPath_probability G v
  rw [Measure.prod_apply (measurable_meeting s t)]
  have inner (x : ℕ → V) : halfPathMeasure G v {y | x s = y t} =
      ENNReal.ofReal (localWalkMean (lazySuccessors G) (localHalfLazy G) t v
        (meetTest s t (segment 0 s x))) := by
    have my : MeasurableSet {y : ℕ → V | x s = y t} := (measurable_pi_apply (X := fun _ : ℕ ↦ V) t) (Set.to_countable {w | x s = w}).measurableSet
    rw [← lintegral_indicator_one my, ← segment_integral G 0 t (fun _ ↦ v) _ (meet_nn s t (segment 0 s x))]
    apply lintegral_congr
    intro y
    by_cases eq : x s = y t <;> simp [meetTest,eventIndicator,segment_last,eq,eq_comm]
  change (∫⁻ x, halfPathMeasure G v {y | x s = y t} ∂halfPathMeasure G u) = _
  simp_rw [inner]
  exact segment_integral G 0 s (fun _ ↦ u) _ (fun xs ↦ half_mean_nonneg _ _ _ _ (meet_nn s t xs))

private theorem pairMeeting_symm (u v : V) (s t : ℕ) :
    pairMeeting G u v s t = pairMeeting G v u t s := by
  letI := halfPath_probability G u
  letI := halfPath_probability G v
  apply (ENNReal.ofReal_eq_ofReal_iff (pairMeeting_nonneg G u v s t)
    (pairMeeting_nonneg G v u t s)).mp
  rw [← pairMeeting_measure, ← pairMeeting_measure,
    ← Measure.prod_swap (μ := halfPathMeasure G u) (ν := halfPathMeasure G v),
    Measure.map_apply measurable_swap (measurable_meeting t s)]
  congr 1
  ext z
  exact eq_comm

private noncomputable def totalMeeting (u v : V) : ℝ≥0∞ :=
  ∑' s : ℕ, ∑' t : ℕ, ENNReal.ofReal (pairMeeting G u v s t)

private theorem totalMeeting_symm (u v : V) : totalMeeting G u v = totalMeeting G v u := by
  unfold totalMeeting
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun t ↦ tsum_congr fun s ↦ congrArg ENNReal.ofReal (pairMeeting_symm G u v s t)

private theorem totalMeeting_next {u w : V} (edge : G.Adj u w) (v : V)
    (finite : totalMeeting G u v < ⊤) : totalMeeting G w v < ⊤ := by
  let c := ENNReal.ofReal (localHalfLazy G u w)
  have positive : 0 < c := by
    apply ENNReal.ofReal_pos.mpr
    have degree : (0 : ℝ) < G.degree u := by exact_mod_cast (Fact.out : ∀ z, 0 < G.degree z) u
    simp [localHalfLazy,edge,edge.ne,degree]
  have each (s t : ℕ) : c * ENNReal.ofReal (pairMeeting G w v s t) ≤
      ENNReal.ofReal (pairMeeting G u v (s+1) t) := by
    rw [← ENNReal.ofReal_mul (localHalfLazy_nonneg G u w),pairMeeting_step]
    apply ENNReal.ofReal_le_ofReal
    exact single_le_sum (fun z _ ↦ mul_nonneg (localHalfLazy_nonneg G u z)
      (pairMeeting_nonneg G z v s t)) (by simp [lazySuccessors,edge])
  have bound : c * totalMeeting G w v ≤ totalMeeting G u v := by
    unfold totalMeeting
    simp only [← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun s ↦ ENNReal.tsum_le_tsum (each s)) ?_
    exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  by_contra! top
  rw [le_antisymm le_top top, ENNReal.mul_top positive.ne'] at bound
  exact finite.not_ge bound

private theorem totalMeeting_walk {u w : V} (p : G.Walk u w) (v : V)
    (finite : totalMeeting G u v < ⊤) : totalMeeting G w v < ⊤ := by
  induction p with
  | nil => exact finite
  | cons edge _ ih => exact ih (totalMeeting_next G edge v finite)

theorem finite_meeting_times (u v : V)
    (finiteSum : (∑' s : ℕ, ∑' t : ℕ, ENNReal.ofReal (pairMeeting G u v s t)) < ⊤) :
    ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v),
      Set.Finite {p : ℕ × ℕ | z.1 p.1 = z.2 p.2} := by
  apply ae_finite_setOf_mem (s := fun p : ℕ × ℕ ↦ {z : (ℕ → V) × (ℕ → V) | z.1 p.1 = z.2 p.2})
  simp_rw [pairMeeting_measure G]
  exact (ENNReal.tsum_prod.trans_lt finiteSum).ne

theorem finite_meeting_times_of_common_root (conn : G.Connected) (o : V)
    (finiteSum : (∑' s : ℕ, ∑' t : ℕ, ENNReal.ofReal (halfMeeting G o s t)) < ⊤)
    (u v : V) :
    ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v),
      Set.Finite {p : ℕ × ℕ | z.1 p.1 = z.2 p.2} := by
  obtain ⟨p⟩ := conn o u
  obtain ⟨q⟩ := conn o v
  have left := totalMeeting_walk G p o finiteSum
  rw [totalMeeting_symm] at left
  have right := totalMeeting_walk G q u left
  rw [totalMeeting_symm] at right
  exact finite_meeting_times G u v right

/-- A realization with summable meeting probabilities has almost surely
only finitely many pairs of meeting times for two independent paths from its root. -/
theorem RealizesDegreeProfile.finite_pair_meeting_times {W : Type} (H : SimpleGraph W)
    [∀ u, Fintype (H.neighborSet u)] [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fact (∀ u, 0 < H.degree u)] {x : ℕ → FiniteRootType} {o : W}
    (graph : RealizesDegreeProfile x W H o)
    (finiteSum : (∑' s : ℕ, ∑' t : ℕ,
      ENNReal.ofReal (meetingCode s t (x (max s t)))) < ⊤) (u v : W) :
    ∀ᵐ z ∂(halfPathMeasure H u).prod (halfPathMeasure H v),
      Set.Finite {p : ℕ × ℕ | z.1 p.1 = z.2 p.2} := by
  refine finite_meeting_times_of_common_root H graph.1 o ?_ u v
  have eq (s t : ℕ) := meetingCode_eq H o s t (graph.2.2 (max s t))
  simpa only [eq] using finiteSum

end Paths

end Erdos64.ExpanderDegreeMoments



