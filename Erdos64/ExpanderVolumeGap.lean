import Erdos64.ExpanderReversibleMeetings
import Erdos64.ExpanderMixing

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph Finset ExpanderExactCycles
open scoped Classical
open private neighborSum directedCut directedCut_card sum_directedCut neighborSum_add
  neighborSum_flip neighborSum_eq_pairs energy from Erdos64.ExpanderMixing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def setVolume (S : Finset V) := ∑ v ∈ S,G.degree v

theorem volume_coarea {h : ℝ}
    (expand : ∀ S : Finset V, 2 * setVolume G S ≤ setVolume G univ →
      h * (setVolume G S : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (nn : ∀ v, 0 ≤ f v)
    (small : 2 * setVolume G (univ.filter (fun v ↦ 0 < f v)) ≤ setVolume G univ) :
    h * (∑ v, (G.degree v : ℝ) * f v) ≤ neighborSum G (fun u v ↦ |f u - f v|) := by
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
        ((Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset sub.subset)).trans small) rfl
      have decomp (v : V) : f v = g v + if v ∈ S then t else 0 := by
        by_cases hv : v ∈ S
        · simp [g, hv]
        · have hz := not_lt.mp (fun pos ↦ hv ((memS v).mpr pos))
          simp [g, hv, (nn v).antisymm' hz]
      have total : (∑ v,(G.degree v : ℝ)*f v) = (∑ v,(G.degree v : ℝ)*g v) + (setVolume G S : ℝ)*t := by
        calc
          _ = ∑ v,((G.degree v : ℝ)*g v + if v ∈ S then (G.degree v : ℝ)*t else 0) := by
            apply sum_congr rfl
            intro v _
            conv_lhs => rw [decomp v,mul_add]
            by_cases hv : v ∈ S <;> simp [hv]
          _ = _ := by
            rw [sum_add_distrib,← sum_filter]
            simp [setVolume,Finset.sum_mul]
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

theorem volume_nonnegative_gap {h : ℝ} (hpos : 0 < h)
    (expand : ∀ S : Finset V, 2 * setVolume G S ≤ setVolume G univ →
      h * (setVolume G S : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (nn : ∀ v, 0 ≤ f v)
    (small : 2 * setVolume G (univ.filter (fun v ↦ 0 < f v)) ≤ setVolume G univ) :
    h^2 * (∑ v, (G.degree v : ℝ)*(f v)^2) ≤ (4) * energy G f := by
  let S := ∑ v, (G.degree v : ℝ)*(f v)^2
  have sNonneg : 0 ≤ S := sum_nonneg (fun _ _ ↦ by positivity)
  have eNonneg : 0 ≤ energy G f :=
    sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ by positivity))
  by_cases zero : S = 0
  · change h^2 * S ≤ _
    rw [zero, mul_zero]
    positivity
  have sPos : 0 < S := (lt_of_le_of_ne sNonneg (Ne.symm zero))
  have tv := volume_coarea G expand (fun v ↦ f v ^ 2) (fun _ ↦ sq_nonneg _) (by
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
  have plusBound : neighborSum G (fun u v ↦ (f u + f v)^2) ≤ 4 * S := by
    calc
      _ ≤ neighborSum G (fun u v ↦ 2 * (f u)^2 + 2 * (f v)^2) :=
        sum_le_sum (fun u _ ↦ sum_le_sum (fun v _ ↦ by nlinarith [sq_nonneg (f u - f v)]))
      _ = 2 * neighborSum G (fun u _ ↦ 2 * (f u)^2) := by
        rw [neighborSum_add, ← neighborSum_flip G (fun u _ ↦ 2 * (f u)^2)]
        ring
      _ = _ := by
        unfold neighborSum
        simp only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
        dsimp [S]
        simp_rw [show ∀ v,(G.degree v : ℝ)*(2*f v^2) = 2*((G.degree v : ℝ)*f v^2) from fun v ↦ by ring]
        rw [← mul_sum]
        ring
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
    _ ≤ energy G f * (4 * S) := squared
    _ = _ := by ring

private theorem volume_median [Nonempty V] (f : V → ℝ) :
    ∃ a : ℝ, 2 * setVolume G (univ.filter (fun v ↦ f v < a)) ≤ setVolume G univ ∧
      2 * setVolume G (univ.filter (fun v ↦ a < f v)) ≤ setVolume G univ := by
  classical
  let values := (univ : Finset V).image f
  have nonempty : values.Nonempty := univ_nonempty.image f
  let below (x : ℝ) := univ.filter (fun v ↦ f v ≤ x)
  let candidates := values.filter (fun x ↦ setVolume G univ ≤ 2 * setVolume G (below x))
  have top : below (values.max' nonempty) = univ := by
    apply filter_true_of_mem
    intro v _
    exact le_max' _ _ (mem_image_of_mem f (mem_univ _))
  have hasCandidate : candidates.Nonempty := ⟨_, mem_filter.mpr
    ⟨max'_mem _ _, by rw [top]; omega⟩⟩
  let a := candidates.min' hasCandidate
  have amem : a ∈ candidates := min'_mem _ _
  have enough : setVolume G univ ≤ 2 * setVolume G (below a) := (mem_filter.mp amem).2
  refine ⟨a, ?_, ?_⟩
  · let L := univ.filter (fun v ↦ f v < a)
    by_contra! big
    change setVolume G univ < 2 * setVolume G L at big
    have existsL : L.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at big
      simp [setVolume] at big
    let b := (L.image f).max' (existsL.image f)
    have bmem : b ∈ L.image f := max'_mem _ _
    obtain ⟨w, hw, hw'⟩ := mem_image.mp bmem
    have small : b < a := hw' ▸ (mem_filter.mp hw).2
    have sub : L ⊆ below b := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _, le_max' _ _ (mem_image_of_mem f hv)⟩
    have nle : setVolume G L ≤ setVolume G (below b) := sum_le_sum_of_subset sub
    have bcan : b ∈ candidates := mem_filter.mpr
      ⟨mem_image.mpr ⟨w, mem_univ _, hw'⟩, by omega⟩
    exact (not_le_of_gt small) (min'_le _ _ bcan)
  · have total := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset V)) (fun v ↦ f v ≤ a) (fun v ↦ G.degree v)
    simp only [not_le] at total
    change setVolume G (below a) + setVolume G (univ.filter (fun v ↦ a < f v)) = setVolume G univ at total
    omega

theorem volume_mean_zero_gap [Nonempty V] {h : ℝ} (hpos : 0 < h)
    (expand : ∀ S : Finset V, 2 * setVolume G S ≤ setVolume G univ →
      h * (setVolume G S : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (center : ∑ u,(G.degree u : ℝ)*f u = 0) :
    h^2 * (∑ u,(G.degree u : ℝ)*(f u)^2) ≤ (4) * energy G f := by
  obtain ⟨a, smallL, smallR⟩ := volume_median G f
  let pos (v : V) := max (f v - a) 0
  let neg (v : V) := max (a - f v) 0
  have p := volume_nonnegative_gap G hpos expand pos (fun _ ↦ le_max_right _ _) (by
    simpa [pos, lt_max_iff] using smallR)
  have n := volume_nonnegative_gap G hpos expand neg (fun _ ↦ le_max_right _ _) (by
    simpa [neg, lt_max_iff] using smallL)
  have split (v : V) : f v - a = pos v - neg v := by
    rcases le_total a (f v) with hv | hv
    · simp [pos, neg, max_eq_left (sub_nonneg.mpr hv), max_eq_right (sub_nonpos.mpr hv)]
    · simp [pos, neg, max_eq_left (sub_nonneg.mpr hv), max_eq_right (sub_nonpos.mpr hv)]
  have sumEnergy : energy G pos + energy G neg ≤ energy G f := by
    unfold energy
    rw [← neighborSum_add]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    have anticorrelation : (pos u - pos v) * (neg u - neg v) ≤ 0 := by
      rcases le_total (f u) (f v) with huv | hvu
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (max_le_max (sub_le_sub_right huv _) le_rfl))
          (sub_nonneg.mpr (max_le_max (sub_le_sub_left huv _) le_rfl))
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (max_le_max (sub_le_sub_right hvu _) le_rfl))
          (sub_nonpos.mpr (max_le_max (sub_le_sub_left hvu _) le_rfl))
    have difference : f u - f v = (pos u - pos v) - (neg u - neg v) := by
      linarith [split u, split v]
    change (pos u - pos v)^2 + (neg u - neg v)^2 ≤ (f u - f v)^2
    rw [difference]
    nlinarith [anticorrelation]
  have sumSquares : (∑ u,(G.degree u : ℝ)*pos u ^ 2) + (∑ u,(G.degree u : ℝ)*neg u ^ 2) = ∑ u,(G.degree u : ℝ)*(f u - a)^2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← mul_add]
    congr 1
    rcases le_total a (f u) with hu | hu
    · simp [pos, neg, max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hu)]
    · simp [pos, neg, max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hu)]
      ring
  have centered : ∑ u,(G.degree u : ℝ)*(f u)^2 ≤ ∑ u,(G.degree u : ℝ)*(f u - a)^2 := by
    have ident (u) : (G.degree u : ℝ)*(f u-a)^2 =
        (G.degree u : ℝ)*(f u)^2 - ((G.degree u : ℝ)*f u)*(2*a) + (G.degree u : ℝ)*a^2 := by ring
    simp_rw [ident]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,center,zero_mul,sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ ↦ by positivity))
  calc
    _ ≤ h^2 * ((∑ u,(G.degree u : ℝ)*pos u ^ 2) + (∑ u,(G.degree u : ℝ)*neg u ^ 2)) := by
      rw [sumSquares]
      exact mul_le_mul_of_nonneg_left centered (sq_nonneg _)
    _ ≤ (4) * (energy G pos + energy G neg) := by
      rw [mul_add, mul_add]
      exact add_le_add p n
    _ ≤ _ := mul_le_mul_of_nonneg_left sumEnergy (by positivity)

end Erdos64.ExpanderDegreeMoments



