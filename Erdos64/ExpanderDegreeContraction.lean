import Erdos64.ExpanderVolumeGap

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph Finset ExpanderExactCycles
open scoped Classical
open private lazy_step_sq energy neighborSum from Erdos64.ExpanderMixing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem edge_weight (pos : ∀ x,0 < G.degree x) (i j : V) :
    G.degree i * halfLazy G i j =
      (if i = j then (G.degree i : ℝ)/2 else 0) + (if G.Adj i j then (1:ℝ)/2 else 0) := by
  have hi : (G.degree i : ℝ) ≠ 0 := by exact_mod_cast (pos i).ne'
  by_cases eq : i = j <;> by_cases adj : G.Adj i j <;> simp [halfLazy,eq,adj] at * <;> field_simp <;> ring

theorem degree_sum_step (pos : ∀ x,0 < G.degree x) (f : V → ℝ) :
    ∑ i,(G.degree i : ℝ)*((halfLazy G).mulVec f i) = ∑ i,(G.degree i : ℝ)*f i := by
  have bal (i j : V) : G.degree i * halfLazy G i j = G.degree j * halfLazy G j i := by
    rw [edge_weight G pos,edge_weight G pos]
    by_cases eq : i = j
    · subst j; rfl
    · simp [eq,Ne.symm eq,G.adj_comm j i]
  change (∑ i,(G.degree i : ℝ)*(∑ j,halfLazy G i j * f j)) = _
  simp only [mul_sum,← mul_assoc]
  conv_lhs => enter [2,i,2,j]; rw [bal i j]
  rw [sum_comm]
  simp_rw [← sum_mul,← mul_sum,halfLazy_row G _ (pos _),mul_one]

def degreeSq (f : V → ℝ) := ∑ i,(G.degree i : ℝ)*(f i)^2

private theorem degree_step_cost (pos : ∀ x,0 < G.degree x) (f : V → ℝ) :
    (∑ i,(G.degree i : ℝ)*(∑ j,halfLazy G i j*(f j-f i)^2)) = (1/2)*energy G f := by
  unfold energy neighborSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,G.neighborFinset_eq_filter,sum_filter]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,edge_weight G pos]
  by_cases eq : i = j
  · subst j; simp
  · by_cases adj : G.Adj i j <;> simp [eq,adj] <;> ring

theorem degree_sq_step [Nonempty V] {h : ℝ} (hp : 0 < h) (pos : ∀ x,0 < G.degree x)
    (expand : ∀ S : Finset V, 2*setVolume G S ≤ setVolume G univ →
      h*(setVolume G S : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (center : ∑ i,(G.degree i : ℝ)*f i = 0) :
    degreeSq G ((halfLazy G).mulVec f) ≤ (1-h^2/16)*degreeSq G f := by
  have gap := volume_mean_zero_gap G hp expand f center
  change h^2 * degreeSq G f ≤ 4*energy G f at gap
  have diag (i : V) : 1/2 ≤ halfLazy G i i := by simp [halfLazy]
  have step := sum_le_sum (s := (univ : Finset V)) (fun i _ ↦
    mul_le_mul_of_nonneg_left (lazy_step_sq _ (halfLazy_nonneg G) (fun i ↦ halfLazy_row G i (pos i))
      diag f i) (Nat.cast_nonneg (G.degree i) : (0:ℝ) ≤ _))
  have regroup (i : V) (a : ℝ) : (G.degree i : ℝ)*(1/2*a) = 1/2*((G.degree i : ℝ)*a) := by ring
  simp_rw [mul_sub,regroup] at step
  rw [sum_sub_distrib,← mul_sum,degree_step_cost G pos] at step
  change degreeSq G _ ≤ (∑ i,(G.degree i : ℝ)*((halfLazy G).mulVec (fun v ↦ (f v)^2) i)) - _ at step
  rw [degree_sum_step G pos] at step
  change degreeSq G _ ≤ degreeSq G f - _ at step
  linarith

/-- A rate strictly between zero and one even when the stated lower bound
on conductance is very small. -/
noncomputable def degreeRate (h : ℝ) := 1 - min (1/2) (h^2/16)

theorem degreeRate_bounds {h : ℝ} (hp : 0 < h) : 0 < degreeRate h ∧ degreeRate h < 1 := by
  have lo : 0 < min (1/2 : ℝ) (h^2/16) := lt_min (by norm_num) (by positivity)
  have hi := min_le_left (1/2 : ℝ) (h^2/16)
  unfold degreeRate
  constructor <;> linarith

theorem degree_sq_power [Nonempty V] {h : ℝ} (hp : 0 < h) (pos : ∀ x,0 < G.degree x)
    (expand : ∀ S : Finset V, 2*setVolume G S ≤ setVolume G univ →
      h*(setVolume G S : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (center : ∑ i,(G.degree i : ℝ)*f i = 0) (t : ℕ) :
    (∑ i,(G.degree i : ℝ)*(((halfLazy G)^t).mulVec f i)) = 0 ∧
    degreeSq G (((halfLazy G)^t).mulVec f) ≤ (degreeRate h)^t*degreeSq G f := by
  induction t with
  | zero => simpa using And.intro center (le_refl (degreeSq G f))
  | succ t ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec]
    constructor
    · rw [degree_sum_step G pos]; exact ih.1
    · have nn : 0 ≤ degreeSq G (((halfLazy G)^t).mulVec f) := sum_nonneg (fun _ _ ↦ by positivity)
      have rate : 1-h^2/16 ≤ degreeRate h := sub_le_sub_left (min_le_right _ _) _
      rw [pow_succ',mul_assoc]
      exact (degree_sq_step G hp pos expand _ ih.1).trans ((mul_le_mul_of_nonneg_right rate nn).trans
        (mul_le_mul_of_nonneg_left ih.2 (degreeRate_bounds hp).1.le))

theorem degree_pointwise_sq [Nonempty V] {h : ℝ} (hp : 0 < h) (pos : ∀ x,0 < G.degree x)
    (expand : ∀ S : Finset V, 2*setVolume G S ≤ setVolume G univ →
      h*(setVolume G S : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (u v : V) (t : ℕ) :
    (G.degree u : ℝ)*(((halfLazy G)^t) u v-degreeMass G v)^2 ≤
      degreeRate h ^ t * (G.degree v : ℝ) := by
  let a := degreeMass G v
  let I : V → ℝ := Pi.single v 1
  let f := I - (fun _ : V ↦ a)
  have vp : 0 < volume G := Finset.sum_pos (fun i _ ↦ by exact_mod_cast pos i) univ_nonempty
  have av : volume G * a = G.degree v := by dsimp [a,degreeMass]; field_simp
  have an : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) vp.le
  have point (x : V) : (G.degree x : ℝ)*I x = if x = v then (G.degree v : ℝ) else 0 := by
    by_cases eq : x = v
    · subst x; simp [I]
    · simp [I,Pi.single_apply,eq,Ne.symm eq]
  have pointSq (x : V) : (I x)^2 = I x := by by_cases eq : x = v <;> simp [I,Pi.single_apply,eq,Ne.symm]
  have total : (∑ x,(G.degree x : ℝ)*I x) = G.degree v := by simp_rw [point]; simp
  have center : ∑ x,(G.degree x : ℝ)*f x = 0 := by
    simp only [f,Pi.sub_apply,mul_sub,sum_sub_distrib,← sum_mul,total]
    change _ - volume G*a = 0
    rw [av,sub_self]
  have initial : degreeSq G f ≤ G.degree v := by
    have term (x) : (G.degree x : ℝ)*(f x)^2 =
        G.degree x*I x - ((G.degree x : ℝ)*I x)*(2*a) + G.degree x*a^2 := by
      change _ * (I x-a)^2 = _
      nlinarith only [congrArg (fun b : ℝ ↦ (G.degree x : ℝ)*b) (pointSq x)]
    simp only [degreeSq,term,sum_add_distrib,sum_sub_distrib,← sum_mul,total]
    change _ + volume G*a^2 ≤ _
    nlinarith [congrArg (fun b : ℝ ↦ b*a) av,mul_nonneg (Nat.cast_nonneg (G.degree v) : (0:ℝ) ≤ _) an]
  have uniform (k : ℕ) : ((halfLazy G)^k).mulVec (fun _ ↦ a) = fun _ ↦ a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih]
      funext x
      change (∑ y,halfLazy G x y*a) = a
      rw [← sum_mul,halfLazy_row G x (pos x),one_mul]
  have coord : ((halfLazy G)^t).mulVec f u = ((halfLazy G)^t) u v-a := by
    simp only [f,I,Matrix.mulVec_sub,Matrix.mulVec_single_one,uniform,Pi.sub_apply,Matrix.col,Matrix.transpose_apply]
  rw [← show a = degreeMass G v from rfl,← coord]
  exact (single_le_sum (f := fun x ↦ (G.degree x : ℝ)*(((halfLazy G)^t).mulVec f x)^2)
    (fun _ _ ↦ by positivity) (mem_univ u)).trans (((degree_sq_power G hp pos expand f center t).2).trans
    (mul_le_mul_of_nonneg_left initial (pow_nonneg (degreeRate_bounds hp).1.le _)))

theorem conductance_meeting_bound [Nonempty V] {h : ℝ} (hp : 0 < h) (pos : ∀ x,0 < G.degree x)
    (expand : ∀ S : Finset V, 2*setVolume G S ≤ setVolume G univ →
      h*(setVolume G S : ℝ) ≤ (cutEdges G (S : Set V)).ncard) (s t : ℕ) :
    (∑ x,degreeMass G x * ∑ z,((halfLazy G)^s) x z * ((halfLazy G)^t) x z)
      ≤ (∑ z,(degreeMass G z)^2) + (Real.sqrt (degreeRate h))^(s+t) := by
  have vp : 0 < volume G := Finset.sum_pos (fun i _ ↦ by exact_mod_cast pos i) univ_nonempty
  apply degree_walk_meeting_bound G pos vp _ s t
  intro k z
  have sq := degree_pointwise_sq G hp pos expand z z k
  rw [mul_comm (degreeRate h ^ k)] at sq
  have zz : (0:ℝ) < G.degree z := by exact_mod_cast pos z
  have same : (Real.sqrt (degreeRate h)^k)^2 = degreeRate h^k := by
    rw [← pow_mul,pow_mul',Real.sq_sqrt (degreeRate_bounds hp).1.le]
  have b := (mul_le_mul_iff_right₀ zz).mp sq
  rw [← same] at b
  nlinarith [pow_nonneg (Real.sqrt_nonneg (degreeRate h)) k,
    sq_nonneg (((halfLazy G)^k) z z-degreeMass G z-Real.sqrt (degreeRate h)^k)]

end Erdos64.ExpanderDegreeMoments





