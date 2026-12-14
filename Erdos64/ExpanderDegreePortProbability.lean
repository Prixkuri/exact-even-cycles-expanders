import Erdos64.ExpanderDegreeShoreExit

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph MeasureTheory ExpanderExactCycles
open scoped Classical ENNReal
open private segment segment_integral segment_measurable from Erdos64.ExpanderDegreeWalkLaw
open private prefix_at prefix_hit from Erdos64.ExpanderDegreeTraceRoutes
open private half_mean_nonneg from Erdos64.ExpanderDegreeMeetingLimit

variable {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private theorem segment_eq_prefix (a n : ℕ) (z : ℕ → V) :
    segment a n z = tracePrefix (fun j ↦ z (a+j)) n := by
  induction n generalizing a with
  | zero => simp only [tracePrefix,List.ofFn_succ,Fin.val_zero,Nat.add_zero,List.ofFn_zero]; rfl
  | succ n ih =>
    change z a :: segment (a+1) n z = _
    conv_rhs => rw [tracePrefix,List.ofFn_succ]
    rw [ih]
    simp only [Nat.add_zero,tracePrefix,Fin.val_zero,Fin.val_succ,Nat.add_right_comm,Nat.add_assoc]

/-- Finite rectangular observations of two independent infinite trajectories
have exactly the nested finite-walk expectation. -/
theorem halfPair_prefix_event (r s : V) (n m : ℕ) (P : List V → List V → Prop) :
    ((halfPathMeasure G r).prod (halfPathMeasure G s))
      {z | P (tracePrefix z.1 n) (tracePrefix z.2 m)} =
    ENNReal.ofReal (localWalkMean (lazySuccessors G) (localHalfLazy G) n r
      (fun xs ↦ localWalkMean (lazySuccessors G) (localHalfLazy G) m s
        (fun ys ↦ eventIndicator (P xs ys)))) := by
  letI := halfPath_probability G s
  let F (xs ys : List V) := eventIndicator (P xs ys)
  have nn xs ys : 0 ≤ F xs ys := by
    unfold F eventIndicator
    split <;> norm_num
  have prefix_meas (k : ℕ) [MeasurableSpace (List V)] : Measurable (tracePrefix (V := V) · k) :=
    (measurable_of_countable (List.ofFn (n := k+1))).comp
      (measurable_pi_lambda _ (fun i ↦ measurable_pi_apply i.val))
  letI : MeasurableSpace (List V) := ⊤
  letI : MeasurableSingletonClass (List V) := ⟨fun _ ↦ trivial⟩
  have mp : Measurable fun z : (ℕ → V) × (ℕ → V) ↦ (tracePrefix z.1 n, tracePrefix z.2 m) :=
    ((prefix_meas n).comp measurable_fst).prodMk ((prefix_meas m).comp measurable_snd)
  have ms : MeasurableSet {z : (ℕ → V) × (ℕ → V) | P (tracePrefix z.1 n) (tracePrefix z.2 m)} := by
    change MeasurableSet ((fun z : (ℕ → V) × (ℕ → V) ↦ (tracePrefix z.1 n, tracePrefix z.2 m))
      ⁻¹' {p : List V × List V | P p.1 p.2})
    exact mp (Set.to_countable _).measurableSet
  rw [Measure.prod_apply ms]
  have inner (x : ℕ → V) : halfPathMeasure G s {y | P (tracePrefix x n) (tracePrefix y m)} =
      ENNReal.ofReal (localWalkMean (lazySuccessors G) (localHalfLazy G) m s (F (tracePrefix x n))) := by
    have my : MeasurableSet {y : ℕ → V | P (tracePrefix x n) (tracePrefix y m)} := by
      change MeasurableSet ((fun y : ℕ → V ↦ tracePrefix y m) ⁻¹' {l | P (tracePrefix x n) l})
      exact prefix_meas m trivial
    rw [← lintegral_indicator_one my, ← segment_integral G 0 m (fun _ ↦ s) _ (nn _)]
    apply lintegral_congr
    intro y
    by_cases h : P (tracePrefix x n) (tracePrefix y m) <;>
      simp [segment_eq_prefix,F,eventIndicator,h]
  change (∫⁻ x, halfPathMeasure G s {y | P (tracePrefix x n) (tracePrefix y m)} ∂halfPathMeasure G r) = _
  simp_rw [inner]
  simpa only [segment_eq_prefix,Nat.zero_add] using
    segment_integral G 0 n (fun _ ↦ r) (fun xs ↦ localWalkMean (lazySuccessors G) (localHalfLazy G)
      m s (F xs)) (fun xs ↦ half_mean_nonneg _ _ _ _ (nn xs))

noncomputable def halfEscapeMass (A : Finset V) (u v : V) (k : ℕ) : ℝ :=
  localWalkMean (lazySuccessors G) (localHalfLazy G) k u (fun xs ↦
    localWalkMean (lazySuccessors G) (localHalfLazy G) k v
      (fun ys ↦ eventIndicator (ArcWindowSafe A k xs ys)))

theorem shoreExit_uniform_tail {ι : Type} [Fintype ι] (root : ι → V) (c : ShoreExit V ι)
    (distinct : c.first ≠ c.second)
    (positive : 0 < halfFamilyMeasure G root {z | c.tailEvent z}) :
    ∃ ε > 0, ∀ k, ε ≤ halfEscapeMass G c.region c.left c.right k := by
  let mass := halfFamilyMeasure G root {z | c.tailEvent z}
  have finite : mass ≠ ⊤ := measure_ne_top _ _
  refine ⟨mass.toReal,ENNReal.toReal_pos positive.ne' finite,fun k ↦ ?_⟩
  let i := c.leftTime
  let j := c.rightTime
  let P (xs ys : List V) := xs[i]? = some c.left ∧ ys[j]? = some c.right ∧
    ArcWindowSafe c.region k (xs.drop i) (ys.drop j)
  let E : Set ((ℕ → V) × (ℕ → V)) :=
    {z | P (tracePrefix z.1 (k+i)) (tracePrefix z.2 (k+j))}
  have bd : mass ≤ ((halfPathMeasure G (root c.first)).prod (halfPathMeasure G (root c.second))) E := by
    have q := halfFamily_pair G root c.first c.second distinct
    rw [← q.map_eq]
    apply le_trans _ (Measure.le_map_apply q.measurable.aemeasurable E)
    apply measure_mono
    intro z hz
    change c.tailEvent z at hz
    refine ⟨(prefix_at _ _ _ (by omega : i ≤ k+i)).trans (congrArg some hz.1),
      (prefix_at _ _ _ (by omega : j ≤ k+j)).trans (congrArg some hz.2.1),?_,?_,?_⟩
    · intro t a ht _ h
      rw [List.getElem?_drop] at h
      exact prefix_hit h ▸ hz.2.2.1 (i+t) (by omega)
    · intro t a ht _ h
      rw [List.getElem?_drop] at h
      exact prefix_hit h ▸ hz.2.2.2.1 (j+t) (by omega)
    · intro s t a _ _ ha hb
      rw [List.getElem?_drop] at ha hb
      exact hz.2.2.2.2 (i+s) (j+t) (by omega) (by omega)
        ((prefix_hit ha).trans (prefix_hit hb).symm)
  rw [halfPair_prefix_event G _ _ _ _ P] at bd
  have nn (xs ys : List V) : 0 ≤ eventIndicator (ArcWindowSafe c.region k xs ys) := by
    by_cases h : ArcWindowSafe c.region k xs ys <;> simp [eventIndicator,h]
  have restart := half_pair_restart_le G Fact.out i j k k (root c.first) (root c.second)
    c.left c.right (fun xs ys ↦ eventIndicator (ArcWindowSafe c.region k xs ys))
    nn
  have indicator (xs ys) : eventIndicator (P xs ys) =
      if xs[i]? = some c.left ∧ ys[j]? = some c.right
      then eventIndicator (ArcWindowSafe c.region k (xs.drop i) (ys.drop j)) else 0 := by
    by_cases h : xs[i]? = some c.left ∧ ys[j]? = some c.right
    · simp [P,eventIndicator,h]
    · have absent : ¬ P xs ys := fun hp ↦ h ⟨hp.1,hp.2.1⟩
      simp only [eventIndicator,if_neg absent,if_neg h]
  simp_rw [indicator] at bd
  have lower := bd.trans (ENNReal.ofReal_le_ofReal restart)
  rw [← ENNReal.ofReal_toReal finite] at lower
  have nonneg : 0 ≤ halfEscapeMass G c.region c.left c.right k :=
    half_mean_nonneg _ _ _ _ (fun xs ↦ half_mean_nonneg _ _ _ _ (nn xs))
  exact (ENNReal.ofReal_le_ofReal_iff nonneg).mp lower

theorem exists_two_shore_uniform_escape [DecidableEq V] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    ∃ T u v, insert x (insert y B) ⊆ T ∧
      (∃ (p : G.Walk x u) (q : G.Walk y v), p.IsPath ∧ q.IsPath ∧
        Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ z, z ∈ p.support ∨ z ∈ q.support → z ∉ B) ∧
        ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ T) ∧
      ∃ ε > 0, ∀ k, ε ≤ halfEscapeMass G T u v k := by
  obtain ⟨ι,inst,root,c,⟨distinct,contain,routes⟩,positive⟩ :=
    exists_positive_shore_exit G shore noShore transient meeting escape
  letI := inst
  exact ⟨c.region,c.left,c.right,contain,routes,shoreExit_uniform_tail G root c distinct positive⟩

end Erdos64.ExpanderDegreeMoments
