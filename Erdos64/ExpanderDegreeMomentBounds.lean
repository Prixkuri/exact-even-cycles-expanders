import Erdos64.ExpanderReversibleMeetings
import Mathlib.Analysis.MeanInequalitiesPow

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem volume_lower (mind : ∀ x,3 ≤ G.degree x) : 3*(Fintype.card V : ℝ) ≤ volume G := by
  have h := sum_le_sum (s := (univ : Finset V)) (f := fun _ ↦ (3 : ℝ))
    (g := fun x ↦ (G.degree x : ℝ)) (fun x _ ↦ by change (3 : ℝ) ≤ G.degree x; exact_mod_cast mind x)
  simpa [volume,mul_comm] using h

theorem stationary_degree_tail {α A B : ℝ} (ha : 0 < α) (hb : 0 < B)
    (mind : ∀ x,3 ≤ G.degree x) (moment : ∑ x,(G.degree x : ℝ)^(1+α) ≤ A*Fintype.card V) :
    (∑ x ∈ univ.filter (fun x ↦ B < (G.degree x : ℝ)),degreeMass G x) ≤ A/(3*B^α) := by
  let T := univ.filter (fun x ↦ B < (G.degree x : ℝ))
  have cardpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have vl := volume_lower G mind
  have vp : 0 < volume G := by linarith
  have bp := Real.rpow_pos_of_pos hb α
  have cut : (∑ x ∈ T,(G.degree x : ℝ))*B^α ≤ A*Fintype.card V := by
    rw [sum_mul]
    apply le_trans (sum_le_sum (g := fun x ↦ (G.degree x : ℝ)^(1+α)) ?_)
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ ↦ by positivity)).trans moment
    · intro x hx
      have above := (mem_filter.mp hx).2
      have dp : (0:ℝ) < G.degree x := hb.trans above
      change _ ≤ (G.degree x : ℝ)^(1+α)
      rw [Real.rpow_add dp,Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le above.le ha.le) dp.le
  have apos : 0 ≤ A := by
    have h := (sum_nonneg (s := (univ : Finset V)) (f := fun x ↦ (G.degree x : ℝ)^(1+α))
      (fun _ _ ↦ by positivity)).trans moment
    exact nonneg_of_mul_nonneg_left h cardpos
  change (∑ x ∈ T,(G.degree x : ℝ)/volume G) ≤ _
  rw [← sum_div,div_le_div_iff₀ vp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left vl apos]

private theorem power_sum {ι : Type*} (T : Finset ι) (f : ι → ℝ) (nn : ∀ i,0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) : (∑ i ∈ T,(f i)^q) ≤ (∑ i ∈ T,f i)^q := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | insert a S fresh ih =>
    rw [sum_insert fresh,sum_insert fresh]
    exact (add_le_add_left ih _).trans (Real.add_rpow_le_rpow_add (nn a) (sum_nonneg fun _ _ ↦ nn _) hq)

theorem degree_norm_bound {α A : ℝ} (ha : 0 < α) (hl : α ≤ 1)
    (moment : ∑ x,(G.degree x : ℝ)^(1+α) ≤ A*Fintype.card V) :
    Real.sqrt (∑ x,(G.degree x : ℝ)^2) ≤ (A*Fintype.card V)^(1/(1+α)) := by
  have hp : 0 < 1+α := by positivity
  have hq : 1 ≤ 2/(1+α) := (le_div_iff₀ hp).mpr (by linarith)
  have bound := (power_sum (univ : Finset V) (fun x ↦ (G.degree x : ℝ)^(1+α))
    (fun _ ↦ by positivity) hq).trans (Real.rpow_le_rpow (by positivity) moment (by positivity))
  have ex : (1+α)*(2/(1+α)) = 2 := by field_simp
  simp only [← Real.rpow_mul (Nat.cast_nonneg _),ex,Real.rpow_two] at bound
  have nonneg : 0 ≤ A*(Fintype.card V : ℝ) := (sum_nonneg (fun _ _ ↦ by positivity)).trans moment
  have eq : ((A*(Fintype.card V : ℝ))^(1/(1+α)))^2 = (A*Fintype.card V)^(2/(1+α)) := by
    rw [← Real.rpow_two,← Real.rpow_mul nonneg]; congr 1; ring
  exact (Real.sqrt_le_iff).mpr ⟨Real.rpow_nonneg nonneg _,eq.symm ▸ bound⟩

theorem collision_scale_lower {α A : ℝ} (ha : 0 < α) (hl : α ≤ 1) (mind : ∀ x,3 ≤ G.degree x)
    (moment : ∑ x,(G.degree x : ℝ)^(1+α) ≤ A*Fintype.card V) :
    3*A^(-(1/(1+α)))*(Fintype.card V : ℝ)^(α/(1+α)) ≤
      1/Real.sqrt (∑ x,(degreeMass G x)^2) := by
  let n := (Fintype.card V : ℝ)
  have np : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  have vl : 3*n ≤ volume G := volume_lower G mind
  have vp : 0 < volume G := by linarith
  have dp (x) : (0:ℝ) < G.degree x := by exact_mod_cast (show 0 < G.degree x by have := mind x; omega)
  have mp : 0 < ∑ x,(G.degree x : ℝ)^(1+α) := sum_pos (fun x _ ↦ Real.rpow_pos_of_pos (dp x) _) univ_nonempty
  have ap : 0 < A := pos_of_mul_pos_left (mp.trans_le moment) np.le
  have sqp : 0 < ∑ x,(G.degree x : ℝ)^2 := sum_pos (fun x _ ↦ sq_pos_of_pos (dp x)) univ_nonempty
  have id : 1/Real.sqrt (∑ x,(degreeMass G x)^2) = volume G/Real.sqrt (∑ x,(G.degree x : ℝ)^2) := by
    simp only [degreeMass,div_pow,← sum_div,Real.sqrt_div sqp.le,Real.sqrt_sq vp.le]
    field_simp
  rw [id]
  have bound : Real.sqrt (∑ x,(G.degree x : ℝ)^2) ≤ (A*n)^(1/(1+α)) := degree_norm_bound G ha hl moment
  have num : 3*A^(-(1/(1+α)))*n^(α/(1+α)) = (3*n)/(A*n)^(1/(1+α)) := by
    rw [Real.rpow_neg ap.le,Real.mul_rpow ap.le np.le]
    apply (eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos ap _).ne' (Real.rpow_pos_of_pos np _).ne')).mpr
    have comb : n^(α/(1+α))*n^(1/(1+α)) = n := by
      rw [← Real.rpow_add np,show α/(1+α)+1/(1+α) = 1 by field_simp; ring,Real.rpow_one]
    calc
      _ = 3*(A^(1/(1+α)))⁻¹*A^(1/(1+α))*(n^(α/(1+α))*n^(1/(1+α))) := by ring
      _ = _ := by rw [comb]; field_simp
  rw [num]
  exact div_le_div₀ (by positivity) vl (Real.sqrt_pos.mpr sqp) bound

theorem volume_upper {α A : ℝ} (ha : 0 ≤ α) (mind : ∀ x,3 ≤ G.degree x)
    (moment : ∑ x,(G.degree x : ℝ)^(1+α) ≤ A*Fintype.card V) :
    volume G ≤ A*Fintype.card V := by
  apply le_trans (Finset.sum_le_sum (s := (univ : Finset V)) ?_) moment
  intro x _
  have one : (1:ℝ) ≤ G.degree x := by exact_mod_cast (show 1 ≤ G.degree x by have := mind x; omega)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (show (1:ℝ) ≤ 1+α by linarith)

/-- In particular this applies to the vertices lying on short cycles. -/
theorem degreeMass_of_dense_set {α A η : ℝ} (ha : 0 ≤ α) (mind : ∀ x,3 ≤ G.degree x)
    (moment : ∑ x,(G.degree x : ℝ)^(1+α) ≤ A*Fintype.card V) (ηn : 0 ≤ η)
    (S : Finset V) (dense : η*Fintype.card V ≤ S.card) :
    3*η/A ≤ ∑ x ∈ S,degreeMass G x := by
  have np : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have vl := volume_lower G mind
  have vu := volume_upper G ha mind moment
  have vp : 0 < volume G := by linarith
  have ap : 0 < A := pos_of_mul_pos_left (vp.trans_le vu) np.le
  have lower := sum_le_sum (s := S) (f := fun _ ↦ (3:ℝ)) (g := fun x ↦ (G.degree x : ℝ))
    (fun x _ ↦ by change (3:ℝ) ≤ G.degree x; exact_mod_cast mind x)
  simp only [sum_const,nsmul_eq_mul] at lower
  simp only [degreeMass,← sum_div]
  apply (div_le_div_iff₀ ap vp).mpr
  have bound : (3*η)*(Fintype.card V : ℝ) ≤ ∑ x ∈ S,(G.degree x : ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left vu (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) ηn),
    mul_le_mul_of_nonneg_right bound ap.le]

end Erdos64.ExpanderDegreeMoments




