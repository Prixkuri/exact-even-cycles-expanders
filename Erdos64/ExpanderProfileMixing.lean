import Erdos64.ExpanderMixing
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A profile specifies the edge expansion at each nonzero admissible
cardinality. No condition is imposed at the empty set. -/
def EdgeExpansionProfile (p : ℕ → ℝ) : Prop :=
  ∀ T : Finset V, T.Nonempty → 2*T.card ≤ Fintype.card V →
    p T.card * (T.card : ℝ) ≤ (cutEdges G (T : Set V)).ncard

omit [Nonempty V] [DecidableRel G.Adj] in
theorem EdgeExpansionProfile.uniform {p : ℕ → ℝ}
    (profile : EdgeExpansionProfile G p) (antitone : Antitone p) :
    ∀ T : Finset V, 2*T.card ≤ Fintype.card V →
      p (Fintype.card V) * (T.card : ℝ) ≤ (cutEdges G (T : Set V)).ncard := by
  intro T small
  by_cases empty : T = ∅
  · simp [empty]
  have estimate := profile T (nonempty_iff_ne_empty.mpr empty) small
  exact (mul_le_mul_of_nonneg_right (antitone (card_le_univ T)) (Nat.cast_nonneg _)).trans estimate

theorem EdgeExpansionProfile.pointwise_mixing {p : ℕ → ℝ} {D : ℕ}
    (profile : EdgeExpansionProfile G p) (antitone : Antitone p)
    (dp : 0 < D) (hp : 0 < p (Fintype.card V)) (cap : ∀ u, G.degree u ≤ D)
    (t : ℕ) (x y : V) :
    |(lazyKernel G D ^ t) x y - 1/(Fintype.card V : ℝ)| ≤
      mixingRate D (p (Fintype.card V))^t :=
  lazyKernel_pointwise_mixing G dp hp cap (profile.uniform G antitone) t x y

/-- The log-decaying cut bound of §6.19, with the harmless extension at
cardinality zero obtained by using `max 1 k`. -/
noncomputable def logExpansionProfile (κ a : ℝ) (k : ℕ) : ℝ :=
  κ / (Real.log (2 * (max 1 k : ℕ))) ^ a

theorem logExpansionProfile_pos {κ a : ℝ} (hp : 0 < κ) (k : ℕ) :
    0 < logExpansionProfile κ a k := by
  have two : (1:ℝ) < 2 * ((max 1 k : ℕ) : ℝ) := by
    have lower : (1:ℝ) ≤ ((max 1 k : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 k)
    linarith
  exact div_pos hp (Real.rpow_pos_of_pos (Real.log_pos two) _)

theorem logExpansionProfile_antitone {κ a : ℝ} (hp : 0 ≤ κ) (ha : 0 ≤ a) :
    Antitone (logExpansionProfile κ a) := by
  intro j k le
  have pos : 0 < Real.log (2 * (max 1 j : ℕ)) := by
    apply Real.log_pos
    have lower : (1:ℝ) ≤ ((max 1 j : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 j)
    linarith
  have logs : Real.log (2 * (max 1 j : ℕ)) ≤ Real.log (2 * (max 1 k : ℕ)) := by
    apply Real.log_le_log
    · positivity
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (max_le_max_left _ le)) (by norm_num)
  exact div_le_div_of_nonneg_left hp (Real.rpow_pos_of_pos pos _)
    (Real.rpow_le_rpow pos.le logs ha)

theorem log_expansion_pointwise_mixing {κ a : ℝ} (kp : 0 < κ) (an : 0 ≤ a) {D : ℕ}
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D)
    (expand : ∀ T : Finset V, T.Nonempty → 2*T.card ≤ Fintype.card V →
      κ*(T.card : ℝ)/(Real.log (2*(T.card : ℝ)))^a ≤ (cutEdges G (T : Set V)).ncard)
    (t : ℕ) (x y : V) :
    |(lazyKernel G D ^ t) x y - 1/(Fintype.card V : ℝ)| ≤
      mixingRate D (κ/(Real.log (2*(Fintype.card V : ℝ)))^a)^t := by
  have profile : EdgeExpansionProfile G (logExpansionProfile κ a) := by
    intro T ne small
    have one : 1 ≤ T.card := card_pos.mpr ne
    unfold logExpansionProfile
    rw [max_eq_right one]
    convert expand T ne small using 1
    ring
  have le := profile.pointwise_mixing G (logExpansionProfile_antitone kp.le an) dp
    (logExpansionProfile_pos kp _) cap t x y
  have npos : 1 ≤ Fintype.card V := Fintype.card_pos
  simpa only [logExpansionProfile,max_eq_right npos] using le

open private neighborSum directedCut directedCut_card sum_directedCut neighborSum_add
  neighborSum_flip neighborSum_eq_pairs energy from Erdos64.ExpanderMixing

omit [Nonempty V] in
private theorem profile_coarea {h : ℝ} {k : ℕ}
    (expand : ∀ S : Finset V, S.card ≤ k →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (nn : ∀ v, 0 ≤ f v)
    (small : (univ.filter (fun v ↦ 0 < f v)).card ≤ k) :
    h * (∑ v, f v) ≤ neighborSum G (fun u v ↦ |f u - f v|) := by
  classical
  generalize hn : (univ.filter (fun v ↦ 0 < f v)).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    let S := univ.filter (fun v ↦ 0 < f v)
    have memS (v : V) : v ∈ S ↔ 0 < f v := by simp [S]
    by_cases empty : S.Nonempty
    · let t := (S.image f).min' (empty.image f)
      have tmem : t ∈ S.image f := min'_mem _ _
      obtain ⟨w, hw, eqw⟩ := mem_image.mp tmem
      have tpos : 0 < t := eqw ▸ (memS w).mp hw
      have tmin (v : V) (hv : v ∈ S) : t ≤ f v := min'_le _ _ (mem_image_of_mem f hv)
      let g (v : V) := if v ∈ S then f v - t else 0
      have gn (v : V) : 0 ≤ g v := by
        by_cases hv : v ∈ S
        · simpa [g, hv] using tmin v hv
        · simp [g, hv]
      have sub : univ.filter (fun v ↦ 0 < g v) ⊂ S := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro v hv
          by_contra out
          simp [g, out] at hv
        · intro eq
          have hm := eq.symm ▸ hw
          simp [g, hw, eqw] at hm
      have smaller := Finset.card_lt_card sub
      have bound := ih _ (hn ▸ smaller) g gn
        (smaller.le.trans small) rfl
      have decomp (v : V) : f v = g v + if v ∈ S then t else 0 := by
        by_cases hv : v ∈ S
        · simp [g, hv]
        · have hz := not_lt.mp (fun pos ↦ hv ((memS v).mpr pos))
          simp [g, hv, (nn v).antisymm' hz]
      have total : ∑ v, f v = (∑ v, g v) + S.card * t := by
        calc
          _ = ∑ v, (g v + if v ∈ S then t else 0) := sum_congr rfl (fun v _ ↦ decomp v)
          _ = _ := by
            rw [sum_add_distrib]
            congr 1
            rw [← sum_filter]
            simp
      have step (u v : V) : |g u - g v| + (if u ∈ S ∧ v ∉ S then t else 0) ≤
          |f u - f v| := by
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [g, hu, hv, sub_sub_sub_cancel_right]
        · have zv : f v = 0 := (nn v).antisymm' (not_lt.mp (fun p ↦ hv ((memS v).mpr p)))
          simp [g, hu, hv, zv, abs_of_nonneg (nn u), abs_of_nonneg (sub_nonneg.mpr (tmin u hu))]
        · have zu : f u = 0 := (nn u).antisymm' (not_lt.mp (fun p ↦ hu ((memS u).mpr p)))
          simp [g, hu, hv, zu, abs_of_nonneg (nn v), abs_of_nonpos (sub_nonpos.mpr (tmin v hv))]
          linarith
        · have zu : f u = 0 := (nn u).antisymm' (not_lt.mp (fun p ↦ hu ((memS u).mpr p)))
          have zv : f v = 0 := (nn v).antisymm' (not_lt.mp (fun p ↦ hv ((memS v).mpr p)))
          simp [g, hu, hv, zu, zv]
      have cut := mul_le_mul_of_nonneg_right (expand S small) tpos.le
      rw [← directedCut_card G S] at cut
      calc
        _ ≤ neighborSum G (fun u v ↦ |g u - g v|) + (directedCut G S).card * t := by
          rw [total, mul_add, ← mul_assoc]
          exact add_le_add bound cut
        _ ≤ _ := by
          rw [← sum_directedCut G S t, ← neighborSum_add]
          exact sum_le_sum (fun u _ ↦ sum_le_sum (fun v _ ↦ step u v))
    · have zero (v : V) : f v = 0 :=
        (nn v).antisymm' (not_lt.mp (fun pos ↦ empty ⟨v, (memS v).mpr pos⟩))
      simp [neighborSum, zero]

omit [Nonempty V] in
private theorem profile_nonnegative_gap {h : ℝ} {k : ℕ} (hpos : 0 < h) {D : ℕ}
    (degree : ∀ u, G.degree u ≤ D)
    (expand : ∀ S : Finset V, S.card ≤ k →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (nn : ∀ v, 0 ≤ f v)
    (small : (univ.filter (fun v ↦ 0 < f v)).card ≤ k) :
    h^2 * (∑ v, (f v)^2) ≤ (4 * (D : ℝ)) * energy G f := by
  let S := ∑ v, (f v)^2
  have sNonneg : 0 ≤ S := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have eNonneg : 0 ≤ energy G f :=
    sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _))
  by_cases zero : S = 0
  · change h^2 * S ≤ _
    rw [zero, mul_zero]
    positivity
  have sPos : 0 < S := (lt_of_le_of_ne sNonneg (Ne.symm zero))
  have tv := profile_coarea G expand (fun v ↦ f v ^ 2) (fun _ ↦ sq_nonneg _) (by
    have eq : univ.filter (fun v ↦ 0 < f v ^ 2) = univ.filter (fun v ↦ 0 < f v) := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun pos ↦ lt_of_le_of_ne (nn v) (fun z ↦ by simp [← z] at pos),
        fun pos ↦ pow_pos pos _⟩
    simpa only [eq] using small)
  have tv' : h * S ≤ neighborSum G (fun u v ↦ |f u - f v| * (f u + f v)) := by
    apply tv.trans_eq
    unfold neighborSum
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    dsimp only
    rw [show f u ^ 2 - f v ^ 2 = (f u - f v) * (f u + f v) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (nn u) (nn v))]
  have plusBound : neighborSum G (fun u v ↦ (f u + f v)^2) ≤ 4 * (D : ℝ) * S := by
    have first (u : V) : ∑ v ∈ G.neighborFinset u, 2 * (f u)^2 ≤
        (D : ℝ) * (2 * (f u)^2) := by
      simp only [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree u) (by positivity)
    calc
      _ ≤ neighborSum G (fun u v ↦ 2 * (f u)^2 + 2 * (f v)^2) :=
        sum_le_sum (fun u _ ↦ sum_le_sum (fun v _ ↦ by nlinarith [sq_nonneg (f u - f v)]))
      _ = 2 * neighborSum G (fun u _ ↦ 2 * (f u)^2) := by
        rw [neighborSum_add, ← neighborSum_flip G (fun u _ ↦ 2 * (f u)^2)]
        ring
      _ ≤ 2 * (∑ u, (D : ℝ) * (2 * (f u)^2)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ ↦ first u)) (by norm_num)
      _ = _ := by dsimp [S]; simp only [← mul_sum]; ring
  have cauchy : (neighborSum G (fun u v ↦ |f u - f v| * (f u + f v)))^2 ≤
      energy G f * neighborSum G (fun u v ↦ (f u + f v)^2) := by
    unfold energy
    simp only [neighborSum_eq_pairs]
    simpa only [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq
        ((univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2))
        (fun p ↦ |f p.1 - f p.2|) (fun p ↦ f p.1 + f p.2))
  have squared := (pow_le_pow_left₀ (mul_nonneg hpos.le sNonneg) tv' 2).trans
    (cauchy.trans (mul_le_mul_of_nonneg_left plusBound eNonneg))
  change h^2 * S ≤ _
  apply (mul_le_mul_iff_right₀ sPos).mp
  calc
    _ = (h * S)^2 := by ring
    _ ≤ energy G f * (4 * (D : ℝ) * S) := squared
    _ = _ := by ring

omit [Nonempty V] in
/-- The cut profile at size `k` controls the Dirichlet energy of every
nonnegative function supported on at most `k` vertices. -/
theorem EdgeExpansionProfile.localized_energy {p : ℕ → ℝ} {D : ℕ}
    (profile : EdgeExpansionProfile G p) (antitone : Antitone p)
    (cap : ∀ u,G.degree u ≤ D) (k : ℕ) (size : 2*k ≤ Fintype.card V) (pk : 0 < p k)
    (f : V → ℝ) (nn : ∀ u,0 ≤ f u) (support : (univ.filter fun u ↦ 0 < f u).card ≤ k) :
    (p k)^2 * (∑ u,(f u)^2) ≤ (4 * (D : ℝ)) *
      (∑ u,∑ v ∈ G.neighborFinset u,(f u-f v)^2) := by
  apply profile_nonnegative_gap G pk cap _ f nn support
  intro T le
  by_cases empty : T = ∅
  · simp [empty]
  exact (mul_le_mul_of_nonneg_right (antitone le) (Nat.cast_nonneg _)).trans
    (profile T (nonempty_iff_ne_empty.mpr empty) ((Nat.mul_le_mul_left 2 le).trans size))

open private sqNorm lazy_mulVec_bound lazyKernel_nonneg lazyKernel_diag energy_kernel sum_mulVec
  from Erdos64.ExpanderMixing

omit [Nonempty V] in
/-- Before the squared mass reaches the scale of the reciprocal graph size,
truncation to at most k vertices controls the decrease over one lazy step. -/
theorem EdgeExpansionProfile.truncated_step {p : ℕ → ℝ} {D : ℕ}
    (profile : EdgeExpansionProfile G p) (antitone : Antitone p)
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D) (k : ℕ) (size : 2*k ≤ Fintype.card V) (pk : 0 < p k)
    (f : V → ℝ) (nn : ∀ u,0 ≤ f u) (prob : ∑ u,f u = 1)
    (positive : 0 < ∑ u,(f u)^2) (klarge : 4/(∑ u,(f u)^2) ≤ k) :
    (p k)^2 * (∑ u,(f u)^2) / (64*(D:ℝ)^2) ≤
      (∑ u,(f u)^2) - ∑ u,((lazyKernel G D).mulVec f u)^2 := by
  let U := ∑ u,(f u)^2
  let a := U/4
  let g (u : V) := max (f u-a) 0
  have ap : 0 < a := div_pos positive (by norm_num)
  have gn (u) : 0 ≤ g u := le_max_right _ _
  have error (u) : 0 ≤ f u-g u ∧ f u-g u ≤ a ∧ f u-g u ≤ f u := by
    simp only [g]
    by_cases above : 0 ≤ f u-a
    · rw [max_eq_left above]
      exact ⟨by linarith,by linarith,by linarith⟩
    · rw [max_eq_right (le_of_not_ge above)]
      exact ⟨by simpa using nn u,by linarith,by simp⟩
  have support : (univ.filter (fun u ↦ 0 < g u)).card ≤ k := by
    let T := univ.filter (fun u ↦ 0 < g u)
    have term (u) (hu : u ∈ T) : a ≤ f u := by
      have above := (mem_filter.mp hu).2
      by_contra! below
      simp [g,max_eq_right (show f u-a ≤ 0 by linarith)] at above
    have sumA : (T.card : ℝ)*a ≤ 1 := by
      calc
        _ = ∑ _ ∈ T,a := by simp
        _ ≤ ∑ u ∈ T,f u := sum_le_sum term
        _ ≤ _ := prob ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ ↦ nn u)
    have cmp : (T.card : ℝ) ≤ 4/U := by
      apply (le_div_iff₀ positive).mpr
      dsimp [a] at sumA
      linarith
    exact Nat.cast_le.mp (cmp.trans klarge)
  have sumErr : (∑ u,(f u-g u)^2) ≤ a := by
    calc
      _ ≤ ∑ u,a*f u := sum_le_sum fun u _ ↦
        (by rw [pow_two]; exact mul_le_mul (error u).2.1 (error u).2.2 (error u).1 ap.le)
      _ = a := by rw [← mul_sum,prob,mul_one]
  have sqg : U/4 ≤ ∑ u,(g u)^2 := by
    have le : U ≤ ∑ u,(2*(g u)^2+2*(f u-g u)^2) :=
      sum_le_sum fun u _ ↦ by nlinarith only [sq_nonneg (f u-2*g u)]
    rw [sum_add_distrib,← mul_sum,← mul_sum] at le
    dsimp [a] at sumErr
    linarith
  have lipschitz (u v : V) : |g u-g v| ≤ |f u-f v| := by
    dsimp [g]
    by_cases hu : 0 ≤ f u-a <;> by_cases hv : 0 ≤ f v-a
    · rw [max_eq_left hu,max_eq_left hv,sub_sub_sub_cancel_right]
    · rw [max_eq_left hu,max_eq_right (le_of_not_ge hv),sub_zero,abs_of_nonneg hu]
      exact (show f u-a ≤ f u-f v by linarith).trans (le_abs_self _)
    · rw [max_eq_right (le_of_not_ge hu),max_eq_left hv,zero_sub,abs_neg,abs_of_nonneg hv]
      exact (show f v-a ≤ -(f u-f v) by linarith).trans (neg_le_abs _)
    · rw [max_eq_right (le_of_not_ge hu),max_eq_right (le_of_not_ge hv),sub_self,abs_zero]
      exact abs_nonneg _
  have ecomp : energy G g ≤ energy G f :=
    sum_le_sum (fun u _ ↦ sum_le_sum fun v _ ↦ sq_le_sq.mpr (lipschitz u v))
  have gap := (profile.localized_energy G antitone cap k size pk g gn support).trans
    (mul_le_mul_of_nonneg_left ecomp (by positivity))
  have col (j : V) : ∑ i,lazyKernel G D i j = 1 := by
    simpa only [(lazyKernel_symm G D).apply j] using lazyKernel_row G D j
  have step := lazy_mulVec_bound _ (lazyKernel_nonneg G dp cap) (lazyKernel_row G D)
    col (lazyKernel_diag G dp cap) f
  rw [energy_kernel] at step
  have d : 0 < (D:ℝ) := Nat.cast_pos.mpr dp
  have lower : (p k)^2 * U / (64*(D:ℝ)^2) ≤
      (1/2 : ℝ)*(1/(2*(D:ℝ)))*energy G f := by
    have sg := (mul_le_mul_of_nonneg_left sqg (sq_nonneg (p k))).trans gap
    have scaled := mul_le_mul_of_nonneg_right sg (by positivity : 0 ≤ (1:ℝ)/(16*(D:ℝ)^2))
    convert scaled using 1 <;> field_simp <;> ring
  change _ ≤ U - sqNorm ((lazyKernel G D).mulVec f)
  change sqNorm ((lazyKernel G D).mulVec f) ≤ U -
    (1/2 : ℝ)*((1/(2*(D:ℝ)))*energy G f) at step
  linarith

noncomputable def powerExpansionProfile (κ δ : ℝ) (k : ℕ) : ℝ :=
  κ / ((max 1 k : ℕ) : ℝ)^δ

omit [DecidableEq V] [Nonempty V] [DecidableRel G.Adj] in
/-- On a nonempty cut, the power profile is precisely the boundary bound
with exponent `1-δ`. The zero-cardinality convention imposes no extra cut. -/
theorem powerExpansionProfile_iff {κ δ : ℝ} :
    EdgeExpansionProfile G (powerExpansionProfile κ δ) ↔
      ∀ T : Finset V, T.Nonempty → 2*T.card ≤ Fintype.card V →
        κ * (T.card : ℝ)^(1-δ) ≤ (cutEdges G (T : Set V)).ncard := by
  have eq (T : Finset V) (nonempty : T.Nonempty) :
      powerExpansionProfile κ δ T.card * (T.card : ℝ) = κ * (T.card : ℝ)^(1-δ) := by
    have pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
    rw [powerExpansionProfile, max_eq_right (card_pos.mpr nonempty),
      Real.rpow_sub pos, Real.rpow_one, div_mul_eq_mul_div, mul_div_assoc]
  constructor
  · intro h T nonempty small
    rw [← eq T nonempty]
    exact h T nonempty small
  · intro h T nonempty small
    rw [eq T nonempty]
    exact h T nonempty small

theorem powerExpansionProfile_antitone {κ δ : ℝ} (kp : 0 ≤ κ) (δn : 0 ≤ δ) :
    Antitone (powerExpansionProfile κ δ) := by
  intro j k jk
  have jp : (0:ℝ) < (max 1 j : ℕ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 j))
  have hi : ((max 1 j : ℕ):ℝ) ≤ (max 1 k : ℕ) := Nat.cast_le.mpr (max_le_max_left _ jk)
  exact div_le_div_of_nonneg_left kp (Real.rpow_pos_of_pos jp _) (Real.rpow_le_rpow jp.le hi δn)

/-- Logarithmic expansion dominates a power profile of exponent 1/8, with
a positive coefficient depending only on the original profile. This is used
for an integrable heat bound, while mixing uses the original profile. -/
theorem exists_power_profile_le_log {κ a : ℝ} (kp : 0 < κ) (an : 0 ≤ a) :
    ∃ b > 0, ∀ n, powerExpansionProfile b (1/8) n ≤ logExpansionProfile κ a n := by
  let q := 1/(8*(a+1))
  let C := ((2:ℝ)^q/q)^a
  have qp : 0 < q := by dsimp [q]; positivity
  have cp : 0 < C := by dsimp [C]; positivity
  have exponent : q*a ≤ 1/8 := by
    dsimp [q]
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 8*(a+1) by positivity)]
    linarith
  refine ⟨κ/C,div_pos kp cp,fun n ↦ ?_⟩
  let x := ((max 1 n : ℕ) : ℝ)
  have x1 : (1:ℝ) ≤ x := by
    simpa only [x,Nat.cast_one] using (Nat.cast_le.mpr (le_max_left 1 n) :
      ((1:ℕ):ℝ) ≤ ((max 1 n:ℕ):ℝ))
  have xp : 0 < x := zero_lt_one.trans_le x1
  have logp : 0 < Real.log (2*x) := Real.log_pos (by linarith)
  have bound : (Real.log (2*x))^a ≤ C*x^(1/8 : ℝ) := by
    calc
      _ ≤ ((2*x)^q/q)^a :=
        Real.rpow_le_rpow logp.le (Real.log_le_rpow_div (by positivity) qp) an
      _ = C*x^(q*a) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) xp.le]
        rw [show (2:ℝ)^q*x^q/q = ((2:ℝ)^q/q)*x^q by ring,
          Real.mul_rpow (by positivity) (by positivity), ←Real.rpow_mul xp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 exponent) cp.le
  change (κ/C)/x^(1/8:ℝ) ≤ κ/(Real.log (2*x))^a
  rw [div_div]
  exact div_le_div_of_nonneg_left kp.le (by positivity) bound

/-- A polynomial expansion profile gives a power-law decrease of squared
mass. The threshold absorbs the rounding when the support budget is integral. -/
theorem power_profile_dissipation {κ δ : ℝ} (kp : 0 < κ) (δn : 0 ≤ δ) {D : ℕ}
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D)
    (profile : EdgeExpansionProfile G (powerExpansionProfile κ δ))
    (f : V → ℝ) (nn : ∀ u,0 ≤ f u) (prob : ∑ u,f u = 1) :
    let U := ∑ u,(f u)^2
    10/(Fintype.card V : ℝ) ≤ U →
    (κ*(U/5)^δ)^2 * U / (64*(D:ℝ)^2) ≤
      U - ∑ u,((lazyKernel G D).mulVec f u)^2 := by
  intro U threshold
  have np : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have up : 0 < U := (div_pos (by norm_num) np).trans_le threshold
  have ule : U ≤ 1 := by
    have le (u : V) : f u ≤ 1 := prob ▸ single_le_sum (fun x _ ↦ nn x) (mem_univ u)
    calc
      _ ≤ ∑ u,f u := sum_le_sum fun u _ ↦ by rw [pow_two]; exact mul_le_of_le_one_right (nn u) (le u)
      _ = _ := prob
  let k := ⌈4/U⌉₊
  have lower : 4/U ≤ (k : ℝ) := Nat.le_ceil _
  have positive : 0 < (k : ℝ) := (div_pos (by norm_num) up).trans_le lower
  have one : 1 ≤ k := Nat.cast_pos.mp positive
  have ceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4/U)).le
  have upper : (k : ℝ) ≤ 5/U := by
    apply (le_div_iff₀ up).mpr
    have cmp := mul_le_mul_of_nonneg_right ceil up.le
    rw [add_mul,div_mul_cancel₀ _ up.ne',one_mul] at cmp
    linarith
  have region : 2*k ≤ Fintype.card V := by
    have scale := (div_le_iff₀ np).mp threshold
    have small := mul_le_mul_of_nonneg_right ((le_div_iff₀ up).mp upper) (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast (le_of_mul_le_mul_right (by nlinarith only [scale,small]) up :
      (2:ℝ)*k ≤ Fintype.card V)
  let p := powerExpansionProfile κ δ
  have k_eq : p k = κ / (k:ℝ)^δ := by simp only [p,powerExpansionProfile,max_eq_right one]
  have pk : 0 < p k := by rw [k_eq]; exact div_pos kp (Real.rpow_pos_of_pos positive _)
  have norm : κ*(U/5)^δ ≤ p k := by
    rw [k_eq,show U/5 = (5/U)⁻¹ by field_simp,Real.inv_rpow (by positivity),← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left kp.le (Real.rpow_pos_of_pos positive _)
      (Real.rpow_le_rpow positive.le upper δn)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) norm 2) up.le) (by positivity)).trans
      (profile.truncated_step G (powerExpansionProfile_antitone kp.le δn) dp cap k region pk f nn prob up lower)

private theorem inverse_power_growth {e u v γ : ℝ} (en : 0 ≤ e) (el : e ≤ 1)
    (vp : 0 < v) (order : v ≤ u) (gn : 0 ≤ γ)
    (step : γ*u^(1+e) ≤ u-v) : e*γ ≤ v^(-e)-u^(-e) := by
  have up := vp.trans_le order
  let r := v/u
  have rn : 0 ≤ r := div_nonneg vp.le up.le
  have rl : r ≤ 1 := (div_le_one up).mpr order
  have bern := rpow_one_add_le_one_add_mul_self (s := r-1) (by linarith) en el
  rw [show 1+(r-1) = r by ring] at bern
  have loss : γ*u^e ≤ 1-r := by
    change γ*u^e ≤ 1-v/u
    rw [← div_self up.ne',← sub_div]
    apply (le_div_iff₀ up).mpr
    rw [Real.rpow_add up,Real.rpow_one,mul_comm u (u^e),← mul_assoc] at step
    exact step
  have raw : e*γ*v^e ≤ 1-r^e := by
    calc
      _ ≤ e*γ*u^e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow vp.le order en) (mul_nonneg en gn)
      _ ≤ e*(1-r) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left loss en
      _ ≤ _ := by linarith only [bern]
  have p : 0 < v^e := Real.rpow_pos_of_pos vp _
  have q : 0 < u^e := Real.rpow_pos_of_pos up _
  have ratio : r^e = v^e/u^e := Real.div_rpow vp.le up.le e
  refine ((le_div_iff₀ p).2 raw).trans_eq ?_
  rw [ratio,Real.rpow_neg vp.le,Real.rpow_neg up.le]
  field_simp

/-- Above the floor, repeated power-law dissipation forces at least linear
growth of the inverse power. Below the floor, monotonicity keeps the bound. -/
theorem inverse_power_of_dissipation {e γ floor : ℝ}
    (en : 0 ≤ e) (el : e ≤ 1) (gn : 0 ≤ γ) (u : ℕ → ℝ)
    (positive : ∀ t, 0 < u t) (initial : u 0 ≤ 1) (mono : Antitone u)
    (step : ∀ t, floor < u t → γ*(u t)^(1+e) ≤ u t-u (t+1)) :
    ∀ t, u t ≤ floor ∨ 1+e*γ*t ≤ (u t)^(-e) := by
  intro t
  induction t with
  | zero =>
    right
    simp only [Nat.cast_zero,mul_zero,add_zero]
    rw [← Real.one_rpow (-e)]
    exact Real.rpow_le_rpow_of_nonpos (positive 0) initial (neg_nonpos.mpr en)
  | succ t ih =>
    by_cases small : u (t+1) ≤ floor
    · exact Or.inl small
    have order := mono (Nat.le_succ t)
    have prev : floor < u t := (lt_of_not_ge small).trans_le order
    have low := ih.resolve_left prev.not_ge
    have gain := inverse_power_growth en el (positive (t+1)) order gn (step t prev)
    right
    push_cast
    linarith

/-- Applied to each row of the lazy kernel, the recurrence gives a
polynomial inverse-mass bound with a finite-size floor. -/
theorem power_profile_row_mass {κ δ : ℝ} (kp : 0 < κ) (δn : 0 ≤ δ) (δl : 2*δ ≤ 1) {D : ℕ}
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D)
    (profile : EdgeExpansionProfile G (powerExpansionProfile κ δ)) (x : V) (t : ℕ) :
    let U := ∑ y,((lazyKernel G D ^ t) x y)^2
    let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
    U ≤ 10/(Fintype.card V : ℝ) ∨ 1+(2*δ)*γ*t ≤ U^(-(2*δ)) := by
  let K := lazyKernel G D
  let f (t : ℕ) (y : V) := (K^t) x y
  let U (t : ℕ) := ∑ y,(f t y)^2
  let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
  have row := lazyKernel_row G D
  have nnK := lazyKernel_nonneg G dp cap
  have diag := lazyKernel_diag G dp cap
  have col (j : V) : ∑ i,K i j = 1 := by
    dsimp [K]
    simpa only [(lazyKernel_symm G D).apply j] using row j
  have next (t : ℕ) : K.mulVec (f t) = f (t+1) := by
    funext y
    change (∑ z,K y z*(K^t) x z) = (K^(t+1)) x y
    rw [pow_succ,Matrix.mul_apply]
    apply sum_congr rfl
    intro z _
    exact mul_comm _ _ |>.trans (congrArg ((K^t) x z * ·) ((lazyKernel_symm G D).apply z y))
  have prob (t : ℕ) : ∑ y,f t y = 1 := by
    induction t with
    | zero => simp [f,Matrix.one_apply]
    | succ t ih =>
      rw [← next t]
      rw [sum_mulVec K col,ih]
  have nn (t : ℕ) (y : V) : 0 ≤ f t y := by
    induction t generalizing y with
    | zero => simp [f,Matrix.one_apply]; split <;> norm_num
    | succ t ih =>
      rw [← next t]
      exact sum_nonneg fun z _ ↦ mul_nonneg (nnK y z) (ih z)
  have positive (t : ℕ) : 0 < U t := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ ↦ (1:ℝ)) (f t)
    have lower : 1 ≤ Fintype.card V * U t := by simpa [U,prob t] using cs
    exact pos_of_mul_pos_right (zero_lt_one.trans_le lower) (Nat.cast_nonneg _)
  have mono : Antitone U := antitone_nat_of_succ_le fun t ↦ by
    have step := lazy_mulVec_bound K nnK row col diag (f t)
    rw [next] at step
    have nnE : 0 ≤ ∑ i,∑ j,K i j*(f t i-f t j)^2 :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (nnK i j) (sq_nonneg _)
    exact step.trans (sub_le_self _ (mul_nonneg (by norm_num) nnE))
  have initial : U 0 ≤ 1 := by simp [U,f,Matrix.one_apply]
  have step (t : ℕ) (above : 10/(Fintype.card V : ℝ) < U t) :
      γ*(U t)^(1+2*δ) ≤ U t-U (t+1) := by
    have le := power_profile_dissipation G kp δn dp cap profile (f t) (nn t) (prob t) above.le
    rw [next] at le
    convert le using 1
    dsimp only [γ]
    rw [Real.div_rpow (positive t).le (by norm_num),Real.rpow_add (positive t),Real.rpow_one,
      mul_comm (2:ℝ) δ,Real.rpow_mul (positive t).le,Real.rpow_two]
    ring
  exact inverse_power_of_dissipation (by positivity) δl (by dsimp [γ]; positivity)
    U positive initial mono step t

theorem power_profile_row_bound {κ δ : ℝ} (kp : 0 < κ) (δp : 0 < δ) (δl : 2*δ ≤ 1) {D : ℕ}
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D)
    (profile : EdgeExpansionProfile G (powerExpansionProfile κ δ)) (x : V) (t : ℕ) :
    let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
    ∑ y,((lazyKernel G D ^ t) x y)^2 ≤
      10/(Fintype.card V : ℝ) + (1+(2*δ)*γ*t)^(-1/(2*δ)) := by
  intro γ
  let U := ∑ y,((lazyKernel G D ^ t) x y)^2
  let a := 1+(2*δ)*γ*t
  let e := -1/(2*δ)
  have pos : 0 < a := by dsimp [a,γ]; positivity
  have eNeg : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  rcases power_profile_row_mass G kp δp.le δl dp cap profile x t with floor | inv
  · exact floor.trans (le_add_of_nonneg_right (Real.rpow_nonneg pos.le _))
  have le : (U^(-(2*δ)))^e ≤ a^e := Real.rpow_le_rpow_of_nonpos pos inv eNeg
  have id : (-(2*δ))*e = 1 := by dsimp [e]; field_simp
  have nonneg : 0 ≤ U := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.rpow_mul nonneg,id,Real.rpow_one] at le
  exact le.trans (le_add_of_nonneg_left (by positivity))

/-- Off-diagonal heat bound obtained by splitting the walk near its midpoint.
With δ = 1/d this has the power-law tail required for dimensions d > 4. -/
theorem power_profile_heat_bound {κ δ : ℝ} (kp : 0 < κ) (δp : 0 < δ) (δl : 2*δ ≤ 1) {D : ℕ}
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D)
    (profile : EdgeExpansionProfile G (powerExpansionProfile κ δ)) (x y : V) (t : ℕ) :
    let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
    (lazyKernel G D ^ t) x y ≤
      10/(Fintype.card V : ℝ) + (1+(2*δ)*γ*(t/2 : ℕ))^(-1/(2*δ)) := by
  intro γ
  let K := lazyKernel G D
  let a := t/2
  let b := t-a
  let H (s : ℕ) := 10/(Fintype.card V : ℝ) + (1+(2*δ)*γ*s)^(-1/(2*δ))
  have nn (s : ℕ) : 0 ≤ H s := by dsimp [H,γ]; positivity
  have order : a ≤ b := by dsimp [a,b]; omega
  have hb : H b ≤ H a := by
    apply add_le_add_left
    apply Real.rpow_le_rpow_of_nonpos
    · dsimp [γ]; positivity
    · apply add_le_add_left
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr order) (by dsimp [γ]; positivity)
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have split : (K^t) x y = ∑ z,(K^a) x z * (K^b) y z := by
    have length : a+b = t := by dsimp [a,b]; omega
    exact length ▸ (meeting_sum_eq_power K (lazyKernel_symm G D) x y a b).symm
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) ((K^a) x) ((K^b) y)
  have bounds : ((K^t) x y)^2 ≤ (H a)^2 := by
    rw [split]
    calc
      _ ≤ H a * H a := cs.trans (mul_le_mul (power_profile_row_bound G kp δp δl dp cap profile x a)
        ((power_profile_row_bound G kp δp δl dp cap profile y b).trans hb)
        (sum_nonneg fun _ _ ↦ sq_nonneg _) (nn _))
      _ = (H a)^2 := (pow_two (H a)).symm
  exact (le_abs_self _).trans (by simpa only [abs_of_nonneg (nn a)] using sq_le_sq.mp bounds)

/-- The factor t+1 counts pairs of times with sum t. This is the temporal
summability used for the two-walk intersections when d = 1/δ > 4. -/
theorem power_profile_heat_tail_summable {b β : ℝ} (bp : 0 < b) (large : 2 < β) :
    Summable (fun t : ℕ ↦ ((t : ℝ)+1)*(1+b*(t/2 : ℕ))^(-β)) := by
  let c := min 1 b / 2
  have cp : 0 < c := div_pos (lt_min zero_lt_one bp) (by norm_num)
  have summable := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show 1-β < -1 by linarith))
  have rhs : Summable (fun t : ℕ ↦ c^(-β)*((t:ℝ)+1)^(1-β)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using summable.mul_left (c^(-β))
  refine Summable.of_nonneg_of_le (fun t ↦ by positivity) (fun t ↦ ?_) rhs
  have times : (t:ℝ)+1 ≤ 2*((t/2 : ℕ):ℝ)+2 := by
    exact_mod_cast (show t+1 ≤ 2*(t/2)+2 by omega)
  have cmp : c*((t:ℝ)+1) ≤ 1+b*(t/2 : ℕ) := by
    have z := mul_le_mul_of_nonneg_left times cp.le
    have h₁ := min_le_left (1:ℝ) b
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) b)
      (Nat.cast_nonneg (t/2) : (0:ℝ) ≤ ((t/2 : ℕ):ℝ))
    dsimp [c] at z ⊢
    nlinarith only [z,h₁,h₂]
  have bound := Real.rpow_le_rpow_of_nonpos (show 0 < c*((t:ℝ)+1) by positivity) cmp
    (show -β ≤ 0 by linarith)
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq ?_
  rw [Real.mul_rpow cp.le (by positivity),sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one]
  ring

/-- The graph-order gap bound retaining the original logarithmic exponent. -/
theorem log_profile_gap_lower {κ a : ℝ} (kp : 0 < κ) (an : 0 ≤ a)
    {D n : ℕ} (dp : 0 < D) (np : 0 < n) :
    min ((Real.log 2)^(2*a)/4) (κ^2/(32*(D:ℝ)^2)) / (Real.log (2*(n:ℝ)))^(2*a) ≤
      1-mixingRate D (logExpansionProfile κ a n) := by
  let ℓ := Real.log (2*(n:ℝ))
  let g := min ((Real.log 2)^(2*a)/4) (κ^2/(32*(D:ℝ)^2))
  let h := logExpansionProfile κ a n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have leLog : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have ℓp : 0 < ℓ := log2.trans_le leLog
  have gp : 0 < g := lt_min (by positivity) (by positivity)
  have scale : (Real.log 2)^(2*a) ≤ ℓ^(2*a) := Real.rpow_le_rpow log2.le leLog (by positivity)
  have a₁ : g/ℓ^(2*a) ≤ 1/4 :=
    (div_le_iff₀ (Real.rpow_pos_of_pos ℓp _)).mpr (by linarith [min_le_left ((Real.log 2)^(2*a)/4) (κ^2/(32*(D:ℝ)^2))])
  have heq : h = κ/ℓ^a := by
    simp only [h,ℓ,logExpansionProfile,max_eq_right (show 1 ≤ n from np)]
  have a₂ : g/ℓ^(2*a) ≤ h^2/(32*(D:ℝ)^2) := by
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ ℓ^(2*a))).trans_eq ?_
    rw [heq,div_pow,show 2*a = a*2 by ring,Real.rpow_mul ℓp.le,Real.rpow_two]
    ring
  change g/ℓ^(2*a) ≤ 1-mixingRate D h
  unfold mixingRate
  have half : h^2/(16*(D:ℝ)^2)/2 = h^2/(32*(D:ℝ)^2) := by ring
  rcases min_choice (1/2 : ℝ) (h^2/(16*(D:ℝ)^2)) with eq | eq
  · rw [eq]; linarith
  · rw [eq,half]; linarith

/-- Relative mixing for the logarithmic profile takes
`O((log (2n))^(2a+1))` steps. -/
theorem log_profile_relative_mixing_time {κ a : ℝ} (kp : 0 < κ) (an : 0 ≤ a)
    {D : ℕ} (dp : 0 < D) :
    ∃ C > 0, ∀ (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj], (∀ u,H.degree u ≤ D) →
      EdgeExpansionProfile H (logExpansionProfile κ a) →
      ∀ t : ℕ, C*(Real.log (2*(Fintype.card W:ℝ)))^(2*a+1) ≤ t →
      ∀ u v, |(Fintype.card W:ℝ)*(lazyKernel H D ^ t) u v-1| ≤ 1/3 := by
  let g := min ((Real.log 2)^(2*a)/4) (κ^2/(32*(D:ℝ)^2))
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gp : 0 < g := lt_min (by positivity) (by positivity)
  refine ⟨2/g,by positivity,?_⟩
  intro W _ _ _ H _ cap profile t enough u v
  let n := Fintype.card W
  let ℓ := Real.log (2*(n:ℝ))
  let h := logExpansionProfile κ a n
  have np : 0 < n := Fintype.card_pos
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
  have ℓp : 0 < ℓ := Real.log_pos (by linarith)
  have nR : (0:ℝ) < n := Nat.cast_pos.mpr np
  have gap : g/ℓ^(2*a) ≤ 1-mixingRate D h := log_profile_gap_lower kp an dp np
  have base : mixingRate D h ≤ Real.exp (-(g/ℓ^(2*a))) :=
    (show mixingRate D h ≤ -(g/ℓ^(2*a))+1 by linarith).trans (Real.add_one_le_exp _)
  have hp : 0 < h := logExpansionProfile_pos kp _
  have product : 2*ℓ ≤ (t:ℝ)*(g/ℓ^(2*a)) := by
    change 2/g*ℓ^(2*a+1) ≤ (t:ℝ) at enough
    rw [Real.rpow_add ℓp,Real.rpow_one] at enough
    refine (mul_le_mul_of_nonneg_right enough (show 0 ≤ g/ℓ^(2*a) by positivity)).trans_eq' ?_
    field_simp
  have logarithm : Real.log (3*(n:ℝ)) ≤ 2*ℓ := by
    calc
      _ ≤ Real.log ((2*(n:ℝ))^2) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) nR.le]
      _ = _ := by rw [Real.log_pow]; norm_num [ℓ]
  have decay : mixingRate D h^t ≤ 1/(3*(n:ℝ)) := by
    refine (pow_le_pow_left₀ (mixingRate_pos_lt_one dp hp).1.le base t).trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr (show (t:ℝ)*(-(g/ℓ^(2*a))) ≤ -Real.log (3*(n:ℝ)) by linarith)).trans_eq ?_
    rw [Real.exp_neg,Real.exp_log (by positivity),one_div]
  have bound := profile.pointwise_mixing H (logExpansionProfile_antitone kp.le an) dp hp cap t u v
  change |(n:ℝ)*(lazyKernel H D^t) u v-1| ≤ _
  rw [show (n:ℝ)*(lazyKernel H D^t) u v-1 = (n:ℝ)*((lazyKernel H D^t) u v-1/n) by field_simp,
    abs_mul,abs_of_pos nR]
  exact (mul_le_mul_of_nonneg_left (bound.trans decay) nR.le).trans_eq (by field_simp)

open private lazyKernel_contract from Erdos64.ExpanderMixing

/-- Square-mass bounds at both ends improve the prefactor in the centered
pointwise mixing estimate. Only the middle steps use the global gap. -/
theorem lazyKernel_smoothed_mixing {D : ℕ} {h C : ℝ}
    (dp : 0 < D) (hp : 0 < h) (cap : ∀ u,G.degree u ≤ D)
    (expand : ∀ T : Finset V, 2*T.card ≤ Fintype.card V →
      h*(T.card : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (a r : ℕ) (massBound : ∀ u, ∑ v, ((lazyKernel G D ^ a) u v)^2 ≤ C/Fintype.card V)
    (x y : V) :
    |(lazyKernel G D ^ (2*a+r)) x y - 1/(Fintype.card V : ℝ)| ≤
      C/Fintype.card V * mixingRate D h ^ r := by
  let K := lazyKernel G D
  let n : ℝ := Fintype.card V
  let ρ := mixingRate D h
  let f (s : ℕ) (u z : V) := (K^s) u z - 1/n
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have row (u) : ∑ v,K u v = 1 := lazyKernel_row G D u
  have sym : K.IsSymm := lazyKernel_symm G D
  have col (v) : ∑ u,K u v = 1 := by simpa only [sym.apply v] using row v
  have mass (s : ℕ) (u : V) : ∑ v,(K^s) u v = 1 := by
    induction s generalizing u with
    | zero => simp [Matrix.one_apply]
    | succ s ih =>
      simp only [pow_succ' K,Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum,ih,mul_one,row]
  have center (s) (u) : ∑ z,f s u z = 0 := by
    simp only [f,sum_sub_distrib,mass,sum_const,card_univ,nsmul_eq_mul]
    change 1-n*(1/n) = 0
    field_simp
    ring
  have product (s t : ℕ) (u v : V) :
      ∑ z,f s u z * f t v z = (K^(s+t)) u v - 1/n := by
    have entry (z : V) : f s u z * f t v z =
        (K^s) u z * (K^t) v z - (1/n)*(K^s) u z - (1/n)*(K^t) v z + (1/n)^2 := by
      dsimp [f]; ring
    simp only [entry,sum_add_distrib,sum_sub_distrib,← mul_sum,mass,mul_one,
      meeting_sum_eq_power K sym,sum_const,card_univ,nsmul_eq_mul]
    change _ + n*(1/n)^2 = _
    field_simp
    ring
  have initial (u) : sqNorm (f a u) ≤ C/n := by
    have dot := product a a u u
    have norm := meeting_sum_eq_power K sym u u a a
    rw [← norm] at dot
    simpa only [sqNorm,pow_two] using
      (show ∑ z,f a u z * f a u z ≤ C/n from dot.le.trans
        (sub_le_self _ (by positivity) |>.trans (by simpa only [pow_two] using massBound u)))
  have step (s : ℕ) (u : V) : K.mulVec (f s u) = f (s+1) u := by
    funext z
    change (∑ w,K z w * ((K^s) u w - 1/n)) = (K^(s+1)) u z - 1/n
    simp only [mul_sub,sum_sub_distrib,← sum_mul,row,one_mul,pow_succ K,Matrix.mul_apply]
    congr 1
    apply sum_congr rfl
    intro w _
    rw [sym.apply z w,mul_comm]
  have shrink (s) : sqNorm (f (a+s) x) ≤ (ρ^s)^2*(C/n) := by
    induction s with
    | zero => simpa using initial x
    | succ s ih =>
      rw [← Nat.add_assoc,← step]
      refine (lazyKernel_contract G dp hp cap expand _ (center _ _)).trans ?_
      rw [show (ρ^(s+1))^2 = ρ^2*(ρ^s)^2 by rw [pow_succ' ρ s,mul_pow], mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)
  have cn : 0 ≤ C/n := (sum_nonneg (fun _ _ ↦ sq_nonneg _ : ∀ z ∈ univ,0 ≤ ((K^a) x z)^2)).trans
    (massBound x)
  have rn : 0 ≤ ρ^r := pow_nonneg (mixingRate_pos_lt_one dp hp).1.le _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (f (a+r) x) (f a y)
  have bound := cs.trans (mul_le_mul (shrink r) (initial y)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg (sq_nonneg _) cn))
  rw [product,show a+r+a = 2*a+r by omega] at bound
  have sq : (ρ^r)^2*(C/n)*(C/n) = (C/n*ρ^r)^2 := by ring
  rw [sq] at bound
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg cn rn)).mp (by simpa only [sq_abs] using bound)

/-- The uniform expansion of the whole finite graph bounds the gap
below on the reciprocal scale `n^(-2δ)`. -/
theorem power_profile_gap_lower {κ δ : ℝ} (kp : 0 < κ) (δn : 0 ≤ δ)
    {D n : ℕ} (dp : 0 < D) (np : 0 < n) :
    min (1/4 : ℝ) (κ^2/(32*(D:ℝ)^2)) / (n:ℝ)^(2*δ) ≤
      1-mixingRate D (powerExpansionProfile κ δ n) := by
  let e := 2*δ
  let g := min (1/4 : ℝ) (κ^2/(32*(D:ℝ)^2))
  let h := powerExpansionProfile κ δ n
  have gp : 0 < g := lt_min (by norm_num) (by positivity)
  have ne1 : 1 ≤ (n:ℝ)^e :=
    Real.one_le_rpow (by exact_mod_cast np) (by dsimp [e]; positivity)
  have heq : h = κ/(n:ℝ)^δ := by
    simp only [h,powerExpansionProfile,max_eq_right (show 1 ≤ n from np)]
  change g/(n:ℝ)^e ≤ 1-mixingRate D h
  have a₁ : g/(n:ℝ)^e ≤ 1/4 := (div_le_self gp.le ne1).trans (min_le_left _ _)
  have a₂ : g/(n:ℝ)^e ≤ h^2/(32*(D:ℝ)^2) := by
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (n:ℝ)^e)).trans_eq ?_
    rw [heq,div_pow,show e = δ*2 by dsimp [e]; ring,Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_two]
    ring
  unfold mixingRate
  have half : h^2/(16*(D:ℝ)^2)/2 = h^2/(32*(D:ℝ)^2) := by ring
  rcases min_choice (1/2 : ℝ) (h^2/(16*(D:ℝ)^2)) with eq | eq
  · rw [eq]; linarith
  · rw [eq,half]; linarith

/-- Polynomial profiles give relative mixing in time proportional to
the graph order raised to 2δ. Smoothing avoids a logarithmic factor. -/
theorem power_profile_relative_mixing_time {κ δ : ℝ} (kp : 0 < κ) (δp : 0 < δ)
    (δl : 2*δ ≤ 1) {D : ℕ} (dp : 0 < D) :
    ∃ C > 0, ∀ (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ u,H.degree u ≤ D) → EdgeExpansionProfile H (powerExpansionProfile κ δ) →
      ∀ t : ℕ, C*(Fintype.card W : ℝ)^(2*δ) ≤ t →
      ∀ x y, |(Fintype.card W : ℝ)*(lazyKernel H D ^ t) x y-1| ≤ 1/3 := by
  let e := 2*δ
  let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
  let g := min (1/4 : ℝ) (κ^2/(32*(D:ℝ)^2))
  have Dr : 0 < (D : ℝ) := Nat.cast_pos.mpr dp
  have ep : 0 < e := by dsimp [e]; positivity
  have γp : 0 < γ := by dsimp [γ]; positivity
  have gp : 0 < g := lt_min (by norm_num) (by positivity)
  have logp : 0 < Real.log 33 := Real.log_pos (by norm_num)
  let C := 2/(e*γ)+2+Real.log 33/g
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro W _ _ _ H _ cap profile t late x y
  let n : ℝ := Fintype.card W
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have card1 : 1 ≤ Fintype.card W := Fintype.card_pos
  have n1 : 1 ≤ n := by simpa only [n,Nat.cast_one] using (Nat.cast_le.mpr card1 : (↑(1:ℕ):ℝ) ≤ ↑(Fintype.card W))
  have ne1 : 1 ≤ n^e := Real.one_le_rpow n1 ep.le
  let a : ℕ := ⌈n^e/(e*γ)⌉₊
  have alo : n^e/(e*γ) ≤ a := Nat.le_ceil _
  have ahi : (a:ℝ) ≤ n^e/(e*γ)+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ n^e/(e*γ))).le
  have nle : n^e ≤ 1+e*γ*a := by
    have := (div_le_iff₀ (mul_pos ep γp)).mp alo
    nlinarith
  have warm (u : W) : ∑ v,((lazyKernel H D ^ a) u v)^2 ≤ 11/n := by
    have row := power_profile_row_bound H kp δp δl dp cap profile u a
    change _ ≤ 10/n+(1+e*γ*a)^(-1/e) at row
    have improve := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) nle
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) ep.le)
    rw [← Real.rpow_mul np.le,show e*(-1/e) = -1 by field_simp,Real.rpow_neg_one] at improve
    exact row.trans (by linarith [show (10:ℝ)/n+n⁻¹ = 11/n by ring])
  have hlate : C*n^e ≤ (t:ℝ) := late
  have upper : 2*(a:ℝ) ≤ (2/(e*γ)+2)*n^e := by
    linarith only [ahi,ne1,show (2/(e*γ)+2)*n^e = 2*(n^e/(e*γ))+2*n^e by ring]
  have id : C*n^e = (2/(e*γ)+2)*n^e + (Real.log 33/g)*n^e := by dsimp [C]; ring
  have time : (2*a : ℕ) ≤ t := by
    have slack : 0 ≤ (Real.log 33/g)*n^e := by positivity
    exact_mod_cast (show 2*(a:ℝ) ≤ t by linarith)
  let r := t-2*a
  have tr : 2*a+r = t := Nat.add_sub_of_le time
  have slack : Real.log 33 ≤ (g/n^e)*r := by
    have rr : (t:ℝ) = 2*(a:ℝ)+r := by exact_mod_cast tr.symm
    have need : (Real.log 33/g)*n^e ≤ (r:ℝ) := by linarith
    have mult := mul_le_mul_of_nonneg_left need (show 0 ≤ g/n^e by positivity)
    convert mult using 1
    field_simp
  let h := powerExpansionProfile κ δ (Fintype.card W)
  have heq : h = κ/n^δ := by
    simp only [h,powerExpansionProfile,max_eq_right card1,n]
  have hp : 0 < h := by rw [heq]; positivity
  have factor : g/n^e ≤ 1-mixingRate D h :=
    power_profile_gap_lower kp δp.le dp card1
  have base : mixingRate D h ≤ Real.exp (-(g/n^e)) :=
    (show mixingRate D h ≤ -(g/n^e)+1 by linarith).trans (Real.add_one_le_exp _)
  have decay : mixingRate D h^r ≤ 1/33 := by
    refine (pow_le_pow_left₀ (mixingRate_pos_lt_one dp hp).1.le base r).trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr (show (r:ℝ)*(-(g/n^e)) ≤ -Real.log 33 by nlinarith)).trans_eq ?_
    rw [Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have smoothed := lazyKernel_smoothed_mixing H dp hp cap
    (profile.uniform H (powerExpansionProfile_antitone kp.le δp.le)) a r warm x y
  rw [tr] at smoothed
  change |n*(lazyKernel H D^t) x y-1| ≤ _
  rw [show n*(lazyKernel H D^t) x y-1 = n*((lazyKernel H D^t) x y-1/n) by field_simp,abs_mul,
    abs_of_pos np]
  have last := mul_le_mul_of_nonneg_left (smoothed.trans
    (mul_le_mul_of_nonneg_left decay (by positivity : 0 ≤ 11/n))) np.le
  exact last.trans_eq (by dsimp [n]; field_simp; ring)

end Erdos64.ExpanderExactCycles
