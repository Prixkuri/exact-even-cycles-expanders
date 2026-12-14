import Erdos64.ExpanderDegreeWalkLaw

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph Finset ExpanderExactCycles Filter Topology MeasureTheory
open scoped Classical ENNReal
open private walkRowsAgree_of_embedding edist_le_add_one_of_adj from Erdos64.ExpanderEscapeArcs
open private half_rows from Erdos64.ExpanderDegreeHeatLimit
open private code_ball_iso from Erdos64.ExpanderDegreeStructuralLimit

noncomputable def halfMeeting {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (o : V) (s t : ℕ) : ℝ :=
  localWalkMean (lazySuccessors G) (localHalfLazy G) s o (fun xs ↦
    localWalkMean (lazySuccessors G) (localHalfLazy G) t o (fun ys ↦
      eventIndicator (∃ z, xs[s]? = some z ∧ ys[t]? = some z)))

noncomputable def meetingCode (s t : ℕ) (a : FiniteRootType) : ℝ :=
  halfMeeting (codeRepresentative a).2.1 (codeRepresentative a).2.2 s t

/-- The last departure in either walk is strictly inside the observed ball. -/
theorem meetingCode_eq {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (o : V) (s t : ℕ) {a : FiniteRootType}
    (iso : RootedGraphIso (codeRepresentative a).2.1 (codeRepresentative a).2.2
      (G.induce (rootedBall G o (max s t))) ⟨o,by simp [rootedBall]⟩) :
    meetingCode s t a = halfMeeting G o s t := by
  let F := (codeRepresentative a).2.1
  let p := (codeRepresentative a).2.2
  obtain ⟨e,he⟩ := iso
  let d := (Embedding.induce (rootedBall G o (max s t))).comp e.toEmbedding
  have root : d p = o := congrArg Subtype.val he
  have rows (k : ℕ) (le : k ≤ max s t) :
      WalkRowsAgree d.toEmbedding (lazySuccessors F) (localHalfLazy F) (lazySuccessors G) (localHalfLazy G) k p := by
    apply half_rows (K := localLazyKernel F 1) (J := localLazyKernel G 1)
    refine walkRowsAgree_of_embedding d 1 (max s t) o ?_ k p ?_
    · intro u hu w edge
      have inside : w ∈ rootedBall G o (max s t) := (edist_le_add_one_of_adj edge).trans
        ((ENat.add_one_le_iff (ne_top_of_lt hu)).mpr hu)
      exact ⟨e.symm ⟨w,inside⟩,congrArg Subtype.val (RelIso.apply_symm_apply e _)⟩
    · rw [root,edist_self,zero_add]; exact_mod_cast le
  change halfMeeting F p s t = halfMeeting G o s t
  rw [← root]
  change halfMeeting F p s t = halfMeeting G (d.toEmbedding p) s t
  unfold halfMeeting
  rw [← localWalkMean_map _ _ _ _ _ (rows s (le_max_left _ _))]
  simp_rw [← localWalkMean_map _ _ _ _ _ (rows t (le_max_right _ _))]
  congr 1
  funext xs
  congr 1
  funext ys
  simp only [List.getElem?_map]
  cases xs[s]? <;> cases ys[t]? <;> simp [d.toEmbedding.injective.eq_iff]

theorem finite_meetingCode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pos : ∀ v, 0 < G.degree v) (o : V) (s t : ℕ) :
    meetingCode s t (ballCode G o (max s t)) = ∑ z, (halfLazy G ^ s) o z * (halfLazy G ^ t) o z := by
  obtain ⟨e,he⟩ := code_ball_iso G o (max s t) rfl
  rw [meetingCode_eq G o s t ⟨e.symm,by rw [← he,RelIso.symm_apply_apply]⟩]
  have outside (u v : V) (h : v ∉ lazySuccessors G u) : localHalfLazy G u v = 0 := by
    have h' : v ≠ u ∧ ¬ G.Adj u v := by simpa [lazySuccessors] using h
    simp [localHalfLazy,h'.1.symm,h'.2]
  have eq : localHalfLazy G = halfLazy G := by ext u v; simp only [localHalfLazy,halfLazy]; congr
  simp only [halfMeeting,localWalkMean_eq_walkMean _ _ outside]
  rw [eq]
  exact twoWalkMean_meeting _ (fun v ↦ halfLazy_row G v (pos v)) le_rfl le_rfl _ _

private theorem half_mean_nonneg {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (n : ℕ) (o : V) (f : List V → ℝ) (nn : ∀ l, 0 ≤ f l) :
    0 ≤ localWalkMean (lazySuccessors G) (localHalfLazy G) n o f := by
  induction n generalizing o f with
  | zero => exact nn _
  | succ n ih => exact sum_nonneg (fun v _ ↦ mul_nonneg (localHalfLazy_nonneg G o v) (ih _ _ (fun l ↦ nn _)))

theorem meetingCode_nonneg (s t : ℕ) (a : FiniteRootType) : 0 ≤ meetingCode s t a := by
  apply half_mean_nonneg
  intro xs
  apply half_mean_nonneg
  intro ys
  unfold eventIndicator
  split <;> norm_num

/-- Pointwise convergence of ball masses suffices for the upper bound: every
finite partial sum is bounded before passing to the limit. -/
theorem mean_meeting_limit_le {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (G : ∀ i, SimpleGraph (Fin (n i))) (pos : ∀ i v, 0 < (G i).degree v)
    {h : ℝ} (hp : 0 < h)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (G i) S ≤ setVolume (G i) univ →
      h*(setVolume (G i) S : ℝ) ≤ (cutEdges (G i) (S : Set (Fin (n i)))).ncard)
    (vanish : Tendsto (fun i ↦ ∑ v,(degreeMass (G i) v)^2) atTop (𝓝 0))
    (L : DegreeBallLaw) (s t : ℕ)
    (lim : ∀ a, Tendsto (fun i ↦ ballMass (G i) (max s t) a) atTop (𝓝 (L.prob (max s t) a))) :
    ∫⁻ x, ENNReal.ofReal (meetingCode s t (x (max s t))) ∂L.profileMeasure ≤
      ENNReal.ofReal ((Real.sqrt (degreeRate h))^(s+t)) := by
  classical
  let r := max s t
  rw [L.profile_coordinate_integral r (fun a ↦ ENNReal.ofReal (meetingCode s t a)),lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton,measurableSet_singleton]
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  change (∑ a ∈ F, ENNReal.ofReal (meetingCode s t a) * ENNReal.ofReal (L.prob r a)) ≤ _
  simp_rw [← ENNReal.ofReal_mul (meetingCode_nonneg s t _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg (meetingCode_nonneg _ _ _) (L.nonneg _ a))]
  apply ENNReal.ofReal_le_ofReal
  have l := tendsto_finset_sum F (fun a _ ↦ (tendsto_const_nhds (x := meetingCode s t a)).mul (lim a))
  have b := vanish.add_const ((Real.sqrt (degreeRate h))^(s+t))
  rw [zero_add] at b
  apply le_of_tendsto_of_tendsto l b
  apply Eventually.of_forall
  intro i
  refine le_trans ?_ (conductance_meeting_bound (G i) hp (pos i) (expand i) s t)
  have vp : 0 < volume (G i) := sum_pos (fun v _ ↦ by exact_mod_cast pos i v) univ_nonempty
  change (∑ a ∈ F, meetingCode s t a * ∑ v, if ballCode (G i) v r = a then degreeMass (G i) v else 0) ≤ _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  have nn : 0 ≤ degreeMass (G i) v := div_nonneg (Nat.cast_nonneg _) vp.le
  rw [← mul_sum,← finite_meetingCode (G i) (pos i) v s t,mul_comm]
  simp only [mul_ite,mul_zero,sum_ite_eq]
  split <;> first | rfl | exact mul_nonneg (meetingCode_nonneg _ _ _) nn

theorem stationary_collision_tendsto_zero {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (G : ∀ i, SimpleGraph (Fin (n i))) {α A : ℝ} (ha : 0 < α) (hl : α ≤ 1)
    (mind : ∀ i v, 3 ≤ (G i).degree v)
    (mom : ∀ i, (∑ v, ((G i).degree v : ℝ)^(1+α)) ≤ A*n i) (growth : Tendsto n atTop atTop) :
    Tendsto (fun i ↦ ∑ v,(degreeMass (G i) v)^2) atTop (𝓝 0) := by
  have vp : 0 < volume (G 0) := sum_pos (fun v _ ↦ by exact_mod_cast
    (show 0 < (G 0).degree v by have := mind 0 v; omega)) univ_nonempty
  have vu := volume_upper (G 0) ha.le (mind 0) (by simpa using mom 0)
  have ap : 0 < A := pos_of_mul_pos_left (vp.trans_le vu) (by positivity)
  have ng : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp growth
  have power := (tendsto_rpow_atTop (show 0 < α/(1+α) by positivity)).comp ng
  have bound := power.const_mul_atTop (show 0 < 3*A^(-(1/(1+α))) by positivity)
  let c (i : ℕ) := ∑ v,(degreeMass (G i) v)^2
  have big : Tendsto (fun i ↦ 1/Real.sqrt (c i)) atTop atTop := by
    apply tendsto_atTop_mono _ bound
    intro i
    simpa [c] using collision_scale_lower (G i) ha hl (mind i) (by simpa using mom i)
  have small := (tendsto_inv_atTop_zero.comp big).pow 2
  have nn (i) : 0 ≤ c i := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  simpa only [Function.comp_def,one_div,inv_inv,Real.sq_sqrt (nn _),zero_pow (by decide : 2 ≠ 0)] using small

theorem ae_summable_meetings {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (G : ∀ i, SimpleGraph (Fin (n i))) {α A h : ℝ} (ha : 0 < α) (hl : α ≤ 1) (hp : 0 < h)
    (mind : ∀ i v, 3 ≤ (G i).degree v)
    (mom : ∀ i, (∑ v, ((G i).degree v : ℝ)^(1+α)) ≤ A*n i) (growth : Tendsto n atTop atTop)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (G i) S ≤ setVolume (G i) univ →
      h*(setVolume (G i) S : ℝ) ≤ (cutEdges (G i) (S : Set (Fin (n i)))).ncard)
    (L : DegreeBallLaw) (lim : ∀ r a, Tendsto (fun i ↦ ballMass (G i) r a) atTop (𝓝 (L.prob r a))) :
    ∀ᵐ x ∂L.profileMeasure, (∑' s : ℕ, ∑' t : ℕ, ENNReal.ofReal (meetingCode s t (x (max s t)))) < ⊤ := by
  let f (s t : ℕ) (x : ℕ → FiniteRootType) := ENNReal.ofReal (meetingCode s t (x (max s t)))
  have mf s t : Measurable (f s t) := (measurable_of_countable (fun a ↦ ENNReal.ofReal
    (meetingCode s t a))).comp (measurable_pi_apply _)
  apply ae_lt_top (Measurable.ennreal_tsum (fun s ↦ Measurable.ennreal_tsum (mf s)))
  rw [lintegral_tsum]
  swap
  · exact fun s ↦ (Measurable.ennreal_tsum (mf s)).aemeasurable
  let q := Real.sqrt (degreeRate h)
  have pos (i) (v) : 0 < (G i).degree v := by have := mind i v; omega
  have vanish := stationary_collision_tendsto_zero G ha hl mind mom growth
  have bd (s t) := mean_meeting_limit_le G pos hp expand vanish L s t (lim _)
  have small : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have rate := degreeRate_bounds hp
    dsimp [q]
    nlinarith [Real.sq_sqrt rate.1.le,Real.sqrt_nonneg (degreeRate h)]
  apply ne_of_lt
  calc
    _ ≤ ∑' s : ℕ, ∑' t : ℕ, (ENNReal.ofReal q)^(s+t) := by
      apply ENNReal.tsum_le_tsum
      intro s
      rw [lintegral_tsum (fun t ↦ (mf s t).aemeasurable)]
      exact ENNReal.tsum_le_tsum fun t ↦ (bd s t).trans_eq (ENNReal.ofReal_pow (Real.sqrt_nonneg _) _)
    _ = (1-ENNReal.ofReal q)⁻¹ * (1-ENNReal.ofReal q)⁻¹ := by
      simp only [pow_add,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.tsum_mul_right]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt small)) (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt small))

end Erdos64.ExpanderDegreeMoments

