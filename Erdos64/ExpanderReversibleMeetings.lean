import Erdos64.ExpanderExactCycles

namespace Erdos64.ExpanderDegreeMoments

open Finset SimpleGraph Matrix
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Balanced (μ : V → ℝ) (K : Matrix V V ℝ) : Prop :=
  ∀ x y,μ x * K x y = μ y * K y x

theorem Balanced.pow {μ : V → ℝ} {K : Matrix V V ℝ} (bal : Balanced μ K) (t : ℕ) :
    Balanced μ (K^t) := by
  induction t with
  | zero =>
    intro x y
    by_cases eq : x = y <;> simp [Matrix.one_apply,eq,Ne.symm]
  | succ t ih =>
    intro x y
    conv_lhs => rw [pow_succ,Matrix.mul_apply,Finset.mul_sum]
    conv_rhs => rw [pow_succ',Matrix.mul_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    calc
      _ = (μ x * (K^t) x z) * K z y := by ring
      _ = (μ z * K z y) * (K^t) z x := by rw [ih x z]; ring
      _ = _ := by rw [bal z y]; ring

theorem common_root_meeting {μ : V → ℝ} {K : Matrix V V ℝ} (bal : Balanced μ K) (s t : ℕ) :
    (∑ x,μ x * ∑ z,(K^s) x z * (K^t) x z) = ∑ z,μ z * (K^(s+t)) z z := by
  simp only [Finset.mul_sum,pow_add,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  calc
    _ = (μ x * (K^s) x z) * (K^t) x z := by ring
    _ = _ := by rw [bal.pow s x z]; ring

theorem common_root_meeting_le {μ : V → ℝ} {K : Matrix V V ℝ} (bal : Balanced μ K)
    (nn : ∀ x,0 ≤ μ x) (mass : ∑ x,μ x = 1) {ρ : ℝ}
    (diag : ∀ k x,(K^k) x x ≤ μ x + ρ^k) (s t : ℕ) :
    (∑ x,μ x * ∑ z,(K^s) x z * (K^t) x z) ≤ (∑ z,(μ z)^2) + ρ^(s+t) := by
  rw [common_root_meeting bal]
  calc
    _ ≤ ∑ z,μ z * (μ z + ρ^(s+t)) := sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (diag _ _) (nn z)
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul,pow_two]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def volume : ℝ := ∑ x,(G.degree x : ℝ)
noncomputable def degreeMass (x : V) : ℝ := G.degree x / volume G
noncomputable def halfLazy : Matrix V V ℝ := fun x y ↦
  (if x = y then 1/2 else 0) + (if G.Adj x y then (1 : ℝ)/(2*(G.degree x : ℝ)) else 0)

theorem degreeMass_sum (vol : 0 < volume G) : ∑ x,degreeMass G x = 1 := by
  simp only [degreeMass,← Finset.sum_div]
  exact div_self vol.ne'

theorem halfLazy_balanced (pos : ∀ x,0 < G.degree x) :
    Balanced (degreeMass G) (halfLazy G) := by
  intro x y
  by_cases eq : x = y
  · subst y; rfl
  by_cases adj : G.Adj x y
  · simp only [halfLazy,degreeMass,if_neg eq,if_neg (Ne.symm eq),if_pos adj,if_pos adj.symm,zero_add]
    have hx : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast (pos x).ne'
    have hy : (G.degree y : ℝ) ≠ 0 := by exact_mod_cast (pos y).ne'
    by_cases hv : volume G = 0
    · simp [hv]
    · field_simp <;> ring
  · have back : ¬ G.Adj y x := fun h ↦ adj h.symm
    simp [halfLazy,eq,Ne.symm eq,adj,back]

theorem halfLazy_row (x : V) (pos : 0 < G.degree x) : ∑ y,halfLazy G x y = 1 := by
  have filter : univ.filter (G.Adj x) = G.neighborFinset x := by ext y; simp
  simp only [halfLazy,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  rw [← sum_filter,filter,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
  have hx : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp <;> ring

theorem halfLazy_nonneg (x y : V) : 0 ≤ halfLazy G x y := by
  unfold halfLazy
  positivity

theorem degreeMass_stationary (pos : ∀ x,0 < G.degree x) (y : V) :
    ∑ x,degreeMass G x * halfLazy G x y = degreeMass G y := by
  simp_rw [show ∀ x,degreeMass G x * halfLazy G x y = degreeMass G y * halfLazy G y x from
    fun x ↦ halfLazy_balanced G pos x y]
  rw [← mul_sum,halfLazy_row G y (pos y),mul_one]

theorem degree_walk_meeting_bound (pos : ∀ x,0 < G.degree x) (vol : 0 < volume G)
    {ρ : ℝ} (diag : ∀ (k : ℕ) z,((halfLazy G : Matrix V V ℝ)^k) z z ≤ degreeMass G z + ρ^k)
    (s t : ℕ) :
    (∑ x,degreeMass G x * ∑ z,((halfLazy G : Matrix V V ℝ)^s) x z * ((halfLazy G : Matrix V V ℝ)^t) x z)
      ≤ (∑ z,(degreeMass G z)^2) + ρ^(s+t) :=
  common_root_meeting_le (ρ := ρ) (K := (halfLazy G : Matrix V V ℝ)) (halfLazy_balanced G pos) (fun x ↦ div_nonneg (Nat.cast_nonneg _) vol.le)
    (degreeMass_sum G vol) diag s t

end Erdos64.ExpanderDegreeMoments






