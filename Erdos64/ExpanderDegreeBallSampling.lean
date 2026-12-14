import Erdos64.ExpanderDegreeBallCompatibility
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace Erdos64.ExpanderDegreeMoments

open MeasureTheory
open scoped Classical ENNReal

/-- Consistent probability marginals on the common countable type space. -/
structure DegreeBallLaw where
  prob : ℕ → FiniteRootType → ℝ
  nonneg : ∀ r a,0 ≤ prob r a
  total : ∀ r,HasSum (prob r) 1
  restrict : ∀ s r,s ≤ r → ∀ a,
    HasSum (fun b ↦ if restrictCode s b = a then prob r b else 0) (prob s a)

private noncomputable def ofRealPMF {α : Type*} (p : α → ℝ) (nn : ∀ a,0 ≤ p a)
    (total : HasSum p 1) : PMF α :=
  ⟨fun a ↦ ENNReal.ofReal (p a),ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg nn total.summable,total.tsum_eq,ENNReal.ofReal_one])⟩

namespace DegreeBallLaw

variable (L : DegreeBallLaw)

noncomputable def marginal (r : ℕ) := ofRealPMF (L.prob r) (L.nonneg r) (L.total r)

noncomputable def extend (r : ℕ) (a : FiniteRootType) : PMF FiniteRootType :=
  if h : 0 < L.prob r a then
    ofRealPMF (fun b ↦ (if restrictCode r b = a then L.prob (r+1) b else 0)/L.prob r a)
      (fun b ↦ div_nonneg (by split <;> first | exact L.nonneg _ _ | rfl) h.le)
      (by simpa [div_self h.ne'] using (L.restrict r (r+1) (Nat.le_succ _) a).div_const (L.prob r a))
  else PMF.pure a

private theorem child_le (r : ℕ) (b : FiniteRootType) :
    L.prob (r+1) b ≤ L.prob r (restrictCode r b) := by
  have h := L.restrict r (r+1) (Nat.le_succ _) (restrictCode r b)
  have one := h.summable.sum_le_tsum {b} (fun x _ ↦ by split <;> first | exact L.nonneg _ _ | rfl)
  simpa [h.tsum_eq] using one

theorem joint_weight (r : ℕ) (a b : FiniteRootType) :
    L.marginal r a * L.extend r a b =
      if restrictCode r b = a then L.marginal (r+1) b else 0 := by
  by_cases ha : 0 < L.prob r a
  · simp only [extend,dif_pos ha,marginal,ofRealPMF]
    change ENNReal.ofReal (L.prob r a) * ENNReal.ofReal ((if restrictCode r b = a then L.prob (r+1) b else 0)/L.prob r a) = if restrictCode r b = a then ENNReal.ofReal (L.prob (r+1) b) else 0
    rw [← ENNReal.ofReal_mul (L.nonneg r a)]
    by_cases eq : restrictCode r b = a
    · simp only [if_pos eq]; congr 1; field_simp
    · simp [eq]
  · have hz := (L.nonneg r a).antisymm' (le_of_not_gt ha)
    change ENNReal.ofReal (L.prob r a) * _ = _
    rw [hz,ENNReal.ofReal_zero,zero_mul]
    split_ifs with eq
    · have bound := L.child_le r b
      rw [eq,hz] at bound
      exact (ENNReal.ofReal_eq_zero.mpr bound).symm
    · rfl

theorem bind_extend (r : ℕ) : (L.marginal r).bind (L.extend r) = L.marginal (r+1) := by
  apply PMF.ext
  intro b
  rw [PMF.bind_apply]
  simp_rw [L.joint_weight]
  rw [tsum_eq_single (restrictCode r b) (fun i hi ↦ if_neg hi.symm),if_pos rfl]

theorem restrict_of_supported_extension {r : ℕ} {a b : FiniteRootType}
    (ha : a ∈ (L.marginal r).support) (hb : b ∈ (L.extend r a).support) :
    restrictCode r b = a := by
  by_contra ne
  exact mul_ne_zero ((PMF.mem_support_iff _ _).mp ha) ((PMF.mem_support_iff _ _).mp hb)
    ((L.joint_weight r a b).trans (if_neg ne))

end DegreeBallLaw
end Erdos64.ExpanderDegreeMoments

