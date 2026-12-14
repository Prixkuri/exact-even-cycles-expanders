import Erdos64.ExpanderDegreeStructuralLimit

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
open private code_ball_iso from Erdos64.ExpanderDegreeStructuralLimit
open private rootOnShortCycle_iso_iff from Erdos64.ExpanderRandomRootedLimit

def ShortCycleCode (m : ℕ) (a : FiniteRootType) : Prop :=
  RootOnShortCycle (codeRepresentative a).2.1 (codeRepresentative a).2.2 m

theorem shortCycleCode_ball {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (m : ℕ) :
    ShortCycleCode m (ballCode G v m) ↔ RootOnShortCycle G v m :=
  (rootOnShortCycle_iso_iff (code_ball_iso G v m rfl)).symm.trans
    (rootOnShortCycle_iff_rootedBall G v m).symm

theorem RealizesDegreeProfile.shortCycleCode_iff {x U H o} (h : RealizesDegreeProfile x U H o)
    (m : ℕ) : ShortCycleCode m (x m) ↔ RootOnShortCycle H o m :=
  (rootOnShortCycle_iso_iff (h.2.2 m)).trans (rootOnShortCycle_iff_rootedBall H o m).symm

/-- Each coordinate event has exactly the sum of its limiting type masses,
including events containing infinitely many rooted types. -/
theorem DegreeBallLaw.coordinate_event (L : DegreeBallLaw) (m : ℕ) (S : Set FiniteRootType) :
    L.profileMeasure {x | x m ∈ S} =
      ENNReal.ofReal (∑' a, if a ∈ S then L.prob m a else 0) := by
  classical
  have ms : MeasurableSet S := S.to_countable.measurableSet
  have me : MeasurableSet {x : ℕ → FiniteRootType | x m ∈ S} := (measurable_pi_apply (a := m) (X := fun _ : ℕ ↦ FiniteRootType)) ms
  rw [← lintegral_indicator_one me]
  change (∫⁻ x, (S.indicator 1) (x m) ∂L.profileMeasure) = _
  rw [L.profile_coordinate_integral, lintegral_countable']
  have nn a : 0 ≤ (if a ∈ S then L.prob m a else 0) := by split <;> first | exact L.nonneg _ _ | rfl
  have summ := Summable.of_nonneg_of_le nn (fun a ↦ show (if a ∈ S then L.prob m a else 0) ≤ L.prob m a by
    split <;> first | rfl | exact L.nonneg _ _) (L.total m).summable
  rw [ENNReal.ofReal_tsum_of_nonneg nn summ]
  apply tsum_congr
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change S.indicator 1 a * ENNReal.ofReal (L.prob m a) = _
  by_cases h : a ∈ S <;> simp [h]

theorem degree_limit_short_cycle_mass {α A η : ℝ} {m : ℕ} (ha : 0 < α) (he : 0 ≤ η)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (G : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (G i).degree v)
    (mom : ∀ i, (∑ v, ((G i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (G i) v m)).card : ℝ))
    (L : DegreeBallLaw)
    (lim : ∀ a, Tendsto (fun i ↦ ballMass (G i) m a) atTop (𝓝 (L.prob m a))) :
    ENNReal.ofReal (3*η/A) ≤ L.profileMeasure {x | ShortCycleCode m (x m)} := by
  classical
  change _ ≤ L.profileMeasure {x | x m ∈ {a | ShortCycleCode m a}}
  rw [L.coordinate_event m {a | ShortCycleCode m a}]
  apply ENNReal.ofReal_le_ofReal
  let q a := if ShortCycleCode m a then L.prob m a else 0
  have qnn a : 0 ≤ q a := by dsimp [q]; split <;> first | exact L.nonneg _ _ | rfl
  have qle a : q a ≤ L.prob m a := by dsimp [q]; split <;> first | rfl | exact L.nonneg _ _
  have summ := Summable.of_nonneg_of_le qnn qle (L.total m).summable
  have upper (F : Finset FiniteRootType) : (∑ a ∈ F,(L.prob m a - q a)) ≤ 1-3*η/A := by
    let T := F.filter fun a ↦ ¬ ShortCycleCode m a
    have eq a : L.prob m a - q a = if ¬ ShortCycleCode m a then L.prob m a else 0 := by
      by_cases h : ShortCycleCode m a <;> simp [q,h]
    simp_rw [eq]
    rw [← sum_filter]
    apply le_of_tendsto (tendsto_finset_sum T (fun a _ ↦ lim a))
    apply Eventually.of_forall
    intro i
    let C := univ.filter fun v ↦ RootOnShortCycle (G i) v m
    have low := degreeMass_of_dense_set (G i) ha.le (mind i) (by simpa using mom i) he C
      (by simpa [C] using dense i)
    have vp : 0 < volume (G i) := sum_pos (fun v _ ↦ by exact_mod_cast
      (show 0 < (G i).degree v by have := mind i v; omega)) univ_nonempty
    have bound : (∑ a ∈ T, ballMass (G i) m a) + (∑ v ∈ C, degreeMass (G i) v) ≤ 1 := by
      rw [mass_codes, ← degreeMass_sum (G i) vp]
      change _ + (∑ v ∈ univ.filter _, _) ≤ _
      rw [sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro v _
      have pos : 0 ≤ degreeMass (G i) v := div_nonneg (Nat.cast_nonneg _) vp.le
      simp only [T,mem_filter,shortCycleCode_ball]
      split_ifs <;> simp_all
    linarith
  have bd := ((L.total m).summable.sub summ).tsum_le_of_sum_le upper
  rw [(L.total m).summable.tsum_sub summ,(L.total m).tsum_eq] at bd
  change 3*η/A ≤ ∑' a,q a
  linarith

/-- The density estimate and structural conclusions hold for the same limiting
law and the same graph subsequence. -/
theorem exists_short_cycle_degree_limit {α A η : ℝ} {m : ℕ} (ha : 0 < α) (he : 0 < η)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (G : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (G i).degree v)
    (mom : ∀ i, (∑ v, ((G i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (G i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (G i).Connected)
    (deleted : ∀ i v, ((G i).induce ({v}ᶜ : Set (Fin (n i)))).Connected) :
    ∃ (k : ℕ → ℕ) (L : DegreeBallLaw), StrictMono k ∧
      (∀ r a, Tendsto (fun i ↦ ballMass (G (k i)) r a) atTop (𝓝 (L.prob r a))) ∧
      ENNReal.ofReal (3*η/A) ≤ L.profileMeasure {x | ShortCycleCode m (x m)} ∧
      ∃ x U H o, RealizesDegreeProfile x U H o ∧ Infinite U ∧
        NoFiniteShore H 1 ∧ (∀ v, 3 ≤ Nat.card (H.neighborSet v)) ∧
        RootOnShortCycle H o m ∧ ∃ root, RootedLocallyConverges H o (fun i ↦ G (k i)) root := by
  obtain ⟨k,L,hk,lim,ae⟩ := exists_degree_structural_limit ha G mind mom orders conn deleted
  have mass := degree_limit_short_cycle_mass ha he.le (fun i ↦ G (k i)) (fun i ↦ mind (k i))
    (fun i ↦ mom (k i)) (fun i ↦ dense (k i)) L (lim m)
  have vp : 0 < volume (G 0) := sum_pos (fun v _ ↦ by exact_mod_cast
    (show 0 < (G 0).degree v by have := mind 0 v; omega)) univ_nonempty
  have vu := volume_upper (G 0) ha.le (mind 0) (by simpa using mom 0)
  have ap : 0 < A := pos_of_mul_pos_left (vp.trans_le vu) (by positivity)
  have pos : 0 < ENNReal.ofReal (3*η/A) := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨k,L,hk,lim,mass,?_⟩
  by_contra none
  have absent : ∀ᵐ x ∂L.profileMeasure, ¬ ShortCycleCode m (x m) := by
    filter_upwards [ae] with x hx
    obtain ⟨U,H,o,graph,inf,shore,deg,root⟩ := hx
    intro short
    exact none ⟨x,U,H,o,graph,inf,shore,deg,(graph.shortCycleCode_iff m).mp short,root⟩
  exact (pos.trans_le mass).ne' (by simpa only [ae_iff,not_not] using absent)

end Erdos64.ExpanderDegreeMoments
