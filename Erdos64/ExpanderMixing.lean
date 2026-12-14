import Erdos64.ExpanderExactCycles

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped BigOperators

private def neighborSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : V → V → ℝ) : ℝ :=
  ∑ u, ∑ v ∈ G.neighborFinset u, F u v

private theorem neighborSum_flip {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : V → V → ℝ) :
    neighborSum G (fun u v ↦ F v u) = neighborSum G F := by
  have filter (u : V) : G.neighborFinset u = univ.filter (G.Adj u) := by
    ext v
    simp
  simp only [neighborSum, filter, sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [G.adj_comm v u]

section Coarea

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def directedCut (S : Finset V) : Finset (V × V) :=
  (S ×ˢ (univ \ S)).filter (fun p ↦ G.Adj p.1 p.2)

private theorem directedCut_card (S : Finset V) :
    (directedCut G S).card = (cutEdges G (S : Set V)).ncard := by
  let f (p : V × V) := s(p.1, p.2)
  have mapInj : Set.InjOn f (directedCut G S : Set (V × V)) := by
    rintro ⟨u, v⟩ hu ⟨a, b⟩ ha eq
    change s(u,v) = s(a,b) at eq
    rw [Sym2.mk_eq_mk_iff] at eq
    rcases eq with eq | eq
    · exact eq
    · have hu' : u ∈ S := (mem_product.mp (mem_filter.mp hu).1).1
      have hb' : b ∉ S := (mem_sdiff.mp (mem_product.mp (mem_filter.mp ha).1).2).2
      have h : u = b := congrArg Prod.fst eq
      exact (hb' (h ▸ hu')).elim
  have image : ((directedCut G S).image f : Set (Sym2 V)) = cutEdges G (S : Set V) := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨u,v⟩, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hm, hd⟩ := mem_filter.mp hp
      obtain ⟨hu, hv⟩ := mem_product.mp hm
      exact ⟨hd, u, hu, v, (mem_sdiff.mp hv).2, rfl⟩
    · rintro ⟨h, u, hu, v, hv, rfl⟩
      exact mem_image.mpr ⟨(u,v), mem_filter.mpr
        ⟨mem_product.mpr ⟨hu, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩, h⟩, rfl⟩
  rw [← image, Set.ncard_coe_finset, Finset.card_image_of_injOn mapInj]

private theorem sum_directedCut (S : Finset V) (c : ℝ) :
    neighborSum G (fun u v ↦ if u ∈ S ∧ v ∉ S then c else 0) =
      (directedCut G S).card * c := by
  unfold neighborSum directedCut
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, sum_product]
  rw [← sum_subset (subset_univ S) (fun u _ hu ↦ by
    apply sum_eq_zero
    intro v _
    simp [hu])]
  apply sum_congr rfl
  intro u hu
  rw [← sum_filter]
  have eq : (G.neighborFinset u).filter (fun v ↦ u ∈ S ∧ v ∉ S) =
      ((univ \ S).filter (fun v ↦ G.Adj u v)) := by
    ext v
    simp [hu, and_comm]
  rw [eq, sum_filter]

omit [DecidableEq V] in
private theorem neighborSum_add (F H : V → V → ℝ) :
    neighborSum G (fun u v ↦ F u v + H u v) = neighborSum G F + neighborSum G H := by
  simp only [neighborSum, sum_add_distrib]

private theorem coarea {h : ℝ}
    (expand : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (nn : ∀ v, 0 ≤ f v)
    (small : 2 * (univ.filter (fun v ↦ 0 < f v)).card ≤ Fintype.card V) :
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
        ((Nat.mul_le_mul_left 2 smaller.le).trans small) rfl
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

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem exists_median [Nonempty V] (f : V → ℝ) :
    ∃ a : ℝ, 2 * (univ.filter (fun v ↦ f v < a)).card ≤ Fintype.card V ∧
      2 * (univ.filter (fun v ↦ a < f v)).card ≤ Fintype.card V := by
  classical
  let values := (univ : Finset V).image f
  have nonempty : values.Nonempty := univ_nonempty.image f
  let below (x : ℝ) := univ.filter (fun v ↦ f v ≤ x)
  let candidates := values.filter (fun x ↦ Fintype.card V ≤ 2 * (below x).card)
  have top : below (values.max' nonempty) = univ := by
    apply filter_true_of_mem
    intro v _
    exact le_max' _ _ (mem_image_of_mem f (mem_univ _))
  have hasCandidate : candidates.Nonempty := ⟨_, mem_filter.mpr
    ⟨max'_mem _ _, by rw [top, card_univ]; omega⟩⟩
  let a := candidates.min' hasCandidate
  have amem : a ∈ candidates := min'_mem _ _
  have enough : Fintype.card V ≤ 2 * (below a).card := (mem_filter.mp amem).2
  refine ⟨a, ?_, ?_⟩
  · let L := univ.filter (fun v ↦ f v < a)
    by_contra! big
    change Fintype.card V < 2 * L.card at big
    have existsL : L.Nonempty := card_pos.mp (by omega)
    let b := (L.image f).max' (existsL.image f)
    have bmem : b ∈ L.image f := max'_mem _ _
    obtain ⟨w, hw, hw'⟩ := mem_image.mp bmem
    have small : b < a := hw' ▸ (mem_filter.mp hw).2
    have sub : L ⊆ below b := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _, le_max' _ _ (mem_image_of_mem f hv)⟩
    have nle := card_le_card sub
    have bcan : b ∈ candidates := mem_filter.mpr
      ⟨mem_image.mpr ⟨w, mem_univ _, hw'⟩, by omega⟩
    exact (not_le_of_gt small) (min'_le _ _ bcan)
  · have sum := filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset V)) (fun v ↦ f v ≤ a)
    simp only [not_le, card_univ] at sum
    change (below a).card + _ = _ at sum
    omega

omit [DecidableEq V] in
private theorem neighborSum_eq_pairs (F : V → V → ℝ) :
    neighborSum G F =
      ∑ p ∈ (univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2), F p.1 p.2 := by
  rw [← univ_product_univ, sum_filter, sum_product]
  unfold neighborSum
  apply sum_congr rfl
  intro u _
  rw [← sum_filter]
  congr 1
  ext v
  simp

private def energy (f : V → ℝ) := neighborSum G (fun u v ↦ (f u - f v)^2)

private theorem nonnegative_gap {h : ℝ} (hpos : 0 < h) {D : ℕ}
    (degree : ∀ u, G.degree u ≤ D)
    (expand : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (nn : ∀ v, 0 ≤ f v)
    (small : 2 * (univ.filter (fun v ↦ 0 < f v)).card ≤ Fintype.card V) :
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
  have tv := coarea G expand (fun v ↦ f v ^ 2) (fun _ ↦ sq_nonneg _) (by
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

private theorem mean_zero_gap [Nonempty V] {h : ℝ} (hpos : 0 < h) {D : ℕ}
    (degree : ∀ u, G.degree u ≤ D)
    (expand : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (center : ∑ u, f u = 0) :
    h^2 * (∑ u, (f u)^2) ≤ (4 * (D : ℝ)) * energy G f := by
  obtain ⟨a, smallL, smallR⟩ := exists_median f
  let pos (v : V) := max (f v - a) 0
  let neg (v : V) := max (a - f v) 0
  have p := nonnegative_gap G hpos degree expand pos (fun _ ↦ le_max_right _ _) (by
    simpa [pos, lt_max_iff] using smallR)
  have n := nonnegative_gap G hpos degree expand neg (fun _ ↦ le_max_right _ _) (by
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
  have sumSquares : (∑ u, pos u ^ 2) + (∑ u, neg u ^ 2) = ∑ u, (f u - a)^2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rcases le_total a (f u) with hu | hu
    · simp [pos, neg, max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hu)]
    · simp [pos, neg, max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hu)]
      ring
  have centered : ∑ u, (f u)^2 ≤ ∑ u, (f u - a)^2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, center]
    simp
    positivity
  calc
    _ ≤ h^2 * ((∑ u, pos u ^ 2) + (∑ u, neg u ^ 2)) := by
      rw [sumSquares]
      exact mul_le_mul_of_nonneg_left centered (sq_nonneg _)
    _ ≤ (4 * (D : ℝ)) * (energy G pos + energy G neg) := by
      rw [mul_add, mul_add]
      exact add_le_add p n
    _ ≤ _ := mul_le_mul_of_nonneg_left sumEnergy (by positivity)

end Coarea

section Kernel

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem weighted_sq_le (S : Finset V) (w f : V → ℝ)
    (nonneg : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * (f i)^2 := by
  have wt (i : V) (hi : i ∈ S) : (Real.sqrt (w i))^2 = w i :=
    Real.sq_sqrt (nonneg i hi)
  have sq (i : V) (hi : i ∈ S) : (Real.sqrt (w i) * f i)^2 = w i * (f i)^2 := by
    rw [mul_pow, wt i hi]
  have mix (i : V) (hi : i ∈ S) :
      Real.sqrt (w i) * (Real.sqrt (w i) * f i) = w i * f i := by
    rw [← mul_assoc, ← pow_two, wt i hi]
  simpa only [sum_congr rfl wt, sum_congr rfl sq, sum_congr rfl mix] using
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ Real.sqrt (w i))
      (fun i ↦ Real.sqrt (w i) * f i))

private def sqNorm (f : V → ℝ) := ∑ i, f i ^ 2

omit [DecidableEq V] in
private theorem sum_mulVec (K : Matrix V V ℝ) (col : ∀ j, ∑ i, K i j = 1) (f : V → ℝ) :
    ∑ i, K.mulVec f i = ∑ i, f i := by
  change (∑ i, ∑ j, K i j * f j) = _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, col, one_mul]

private theorem lazy_step_sq (K : Matrix V V ℝ) (nonneg : ∀ i j, 0 ≤ K i j)
    (row : ∀ i, ∑ j, K i j = 1) (diag : ∀ i, 1 / 2 ≤ K i i)
    (f : V → ℝ) (i : V) :
    (K.mulVec f i)^2 ≤ (∑ j, K i j * (f j)^2) - (1 / 2) *
      (∑ j, K i j * (f j - f i)^2) := by
  let w (j : V) := K i j
  let d (j : V) := f j - f i
  let B := ∑ j, w j * (d j)^2
  let A := ∑ j, w j * d j
  have offRow : (∑ j ∈ univ.erase i, w j) ≤ 1 / 2 := by
    have eq := sum_erase_add (univ : Finset V) w (mem_univ i)
    change _ + K i i = ∑ j, K i j at eq
    rw [row i] at eq
    linarith [diag i]
  have offA : (∑ j ∈ univ.erase i, w j * d j) = A := by
    have eq := sum_erase_add (univ : Finset V) (fun j ↦ w j * d j) (mem_univ i)
    simpa only [d, sub_self, mul_zero, add_zero] using eq
  have offB : (∑ j ∈ univ.erase i, w j * (d j)^2) = B := by
    have eq := sum_erase_add (univ : Finset V) (fun j ↦ w j * (d j)^2) (mem_univ i)
    simpa only [d, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using eq
  have BN : 0 ≤ B := sum_nonneg (fun j _ ↦ mul_nonneg (nonneg i j) (sq_nonneg _))
  have AA : A^2 ≤ (1/2) * B := by
    have cs := weighted_sq_le (univ.erase i) w d (fun j _ ↦ nonneg i j)
    rw [offA, offB] at cs
    exact cs.trans (mul_le_mul_of_nonneg_right offRow BN)
  have mulVec : K.mulVec f i = f i + A := by
    change (∑ j, w j * f j) = _
    dsimp only [A, d]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    change _ = f i + (_ - (∑ j, K i j) * f i)
    rw [row i]
    ring
  have sumSq : (∑ j, K i j * (f j)^2) = (f i)^2 + 2 * f i * A + B := by
    calc
      _ = ∑ j, w j * ((f i)^2 + 2 * f i * d j + (d j)^2) :=
        sum_congr rfl (fun j _ ↦ by dsimp [w, d]; ring)
      _ = _ := by
        simp_rw [mul_add]
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul]
        have entry (j : V) : w j * (2 * f i * d j) = (2 * f i) * (w j * d j) := by ring
        simp_rw [entry]
        rw [← mul_sum]
        change (∑ j, K i j) * (f i)^2 + 2*f i*A + B = _
        rw [row i, one_mul]
  rw [mulVec, sumSq]
  change (f i + A)^2 ≤ (f i)^2 + 2*f i*A + B - (1/2)*B
  nlinarith

private theorem lazy_mulVec_bound (K : Matrix V V ℝ) (nonneg : ∀ i j, 0 ≤ K i j)
    (row : ∀ i, ∑ j, K i j = 1) (col : ∀ j, ∑ i, K i j = 1)
    (diag : ∀ i, 1 / 2 ≤ K i i) (f : V → ℝ) :
    sqNorm (K.mulVec f) ≤ sqNorm f - (1/2) * ∑ i, ∑ j, K i j * (f i - f j)^2 := by
  have h := sum_le_sum (s := (univ : Finset V)) (fun i _ ↦ lazy_step_sq K nonneg row diag f i)
  simp only [sum_sub_distrib, ← mul_sum] at h
  have first : ∑ i, ∑ j, K i j * (f j)^2 = sqNorm f := by
    rw [Finset.sum_comm]
    simp only [sqNorm, ← sum_mul, col, one_mul]
  rw [first] at h
  have flip (x y : ℝ) : (y-x)^2 = (x-y)^2 := by ring
  simpa only [sqNorm, flip] using h

end Kernel

section GraphKernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The symmetric lazy walk which uses weight `1/(2D)` on each graph edge
and reserves the remaining mass at its current vertex. -/
noncomputable def lazyKernel (D : ℕ) : Matrix V V ℝ := fun u v ↦
  (if u = v then 1 - (G.degree u : ℝ) * (1 / (2 * (D : ℝ))) else 0) +
    if G.Adj u v then 1 / (2 * (D : ℝ)) else 0

theorem lazyKernel_symm (D : ℕ) : (lazyKernel G D).IsSymm := by
  ext u v
  change lazyKernel G D v u = lazyKernel G D u v
  by_cases eq : u = v
  · subst v; rfl
  · have rev : v ≠ u := fun h ↦ eq h.symm
    simp [lazyKernel, eq, rev, G.adj_comm v u]

theorem lazyKernel_row (D : ℕ) (u : V) :
    ∑ v, lazyKernel G D u v = 1 := by
  have filter : univ.filter (G.Adj u) = G.neighborFinset u := by ext v; simp
  simp only [lazyKernel, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [← sum_filter, filter, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  ring

private theorem lazyKernel_diag {D : ℕ} (positive : 0 < D) (cap : ∀ u, G.degree u ≤ D) (u : V) :
    1/2 ≤ lazyKernel G D u u := by
  have d : 0 < (D : ℝ) := by exact_mod_cast positive
  have ga : (G.degree u : ℝ) ≤ (D : ℝ) := by exact_mod_cast cap u
  have step := mul_le_mul_of_nonneg_right ga (show 0 ≤ (1:ℝ) / (2 * D) by positivity)
  have eq : (D : ℝ) * (1 / (2 * (D:ℝ))) = 1/2 := by field_simp
  rw [eq] at step
  simp only [lazyKernel, ite_true, if_neg (G.loopless u), add_zero]
  linarith

private theorem lazyKernel_nonneg {D : ℕ} (positive : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (u v : V) : 0 ≤ lazyKernel G D u v := by
  by_cases eq : u = v
  · subst v
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans (lazyKernel_diag G positive cap u)
  · simp only [lazyKernel, eq, if_false, zero_add]
    split <;> positivity

private theorem energy_kernel (D : ℕ) (f : V → ℝ) :
    (∑ i, ∑ j, lazyKernel G D i j * (f i - f j)^2) =
      (1 / (2 * (D : ℝ))) * energy G f := by
  unfold energy neighborSum
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  have filter : G.neighborFinset i = univ.filter (G.Adj i) := by ext j; simp
  rw [filter, sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases eq : i = j
  · subst j; simp
  · by_cases adj : G.Adj i j <;> simp [lazyKernel, eq, adj]

/-- An explicit rate depending only on the expansion and the degree bound. -/
noncomputable def mixingRate (D : ℕ) (h : ℝ) : ℝ :=
  1 - min (1/2) (h^2 / (16 * (D : ℝ)^2)) / 2

theorem mixingRate_pos_lt_one {D : ℕ} {h : ℝ} (positive : 0 < D) (hpos : 0 < h) :
    0 < mixingRate D h ∧ mixingRate D h < 1 := by
  have d : 0 < (D : ℝ) := by exact_mod_cast positive
  have gap : 0 < h^2 / (16 * (D : ℝ)^2) := by positivity
  have above : (0:ℝ) < min (1/2) (h^2 / (16 * (D : ℝ)^2)) :=
    lt_min (by norm_num) gap
  have below := min_le_left (1/2 : ℝ) (h^2 / (16 * (D : ℝ)^2))
  unfold mixingRate
  constructor <;> linarith

private theorem lazyKernel_contract [Nonempty V] {D : ℕ} {h : ℝ}
    (positive : 0 < D) (hpos : 0 < h) (cap : ∀ u, G.degree u ≤ D)
    (expands : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (f : V → ℝ) (center : ∑ u, f u = 0) :
    sqNorm ((lazyKernel G D).mulVec f) ≤ mixingRate D h ^ 2 * sqNorm f := by
  have col (j : V) : ∑ i, lazyKernel G D i j = 1 := by
    simpa only [(lazyKernel_symm G D).apply j] using lazyKernel_row G D j
  have step := lazy_mulVec_bound _ (lazyKernel_nonneg G positive cap) (lazyKernel_row G D)
    col (lazyKernel_diag G positive cap) f
  rw [energy_kernel] at step
  have d : 0 < (D : ℝ) := by exact_mod_cast positive
  have gap := mean_zero_gap G hpos cap expands f center
  have lower : (h^2 / (16 * (D : ℝ)^2)) * sqNorm f ≤
      (1/2) * ((1 / (2 * (D : ℝ))) * energy G f) := by
    have scaled := mul_le_mul_of_nonneg_right gap
      (show 0 ≤ (1:ℝ) / (16 * (D : ℝ)^2) by positivity)
    dsimp only [sqNorm]
    convert scaled using 1 <;> (field_simp <;> ring)
  let g := min (1/2) (h^2 / (16 * (D : ℝ)^2))
  have nn : 0 ≤ sqNorm f := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have lower' := (mul_le_mul_of_nonneg_right (min_le_right (1/2) (h^2 / (16 * (D:ℝ)^2))) nn).trans lower
  change g * sqNorm f ≤ _ at lower'
  have rate : 1 - g ≤ mixingRate D h ^ 2 := by
    change 1 - g ≤ (1 - g/2)^2
    nlinarith [sq_nonneg g]
  exact step.trans ((by linarith : sqNorm f - (1/2) * ((1 / (2 * (D : ℝ))) * energy G f)
    ≤ (1-g)*sqNorm f).trans (mul_le_mul_of_nonneg_right rate nn))

/-- The uniform pointwise mixing estimate follows from edge expansion and
the maximum degree bound, with the explicit rate `mixingRate D h`. -/
theorem lazyKernel_pointwise_mixing [Nonempty V] {D : ℕ} {h : ℝ}
    (positive : 0 < D) (hpos : 0 < h) (cap : ∀ u, G.degree u ≤ D)
    (expands : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (t : ℕ) (u v : V) :
    |(lazyKernel G D ^ t) u v - 1 / (Fintype.card V : ℝ)| ≤ mixingRate D h ^ t := by
  let K := lazyKernel G D
  let ρ := mixingRate D h
  let n : ℝ := Fintype.card V
  let f : V → ℝ := Pi.single v 1 - (fun _ ↦ 1/n)
  have npos : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast Fintype.card_pos (α := V)
  have hρ : 0 < ρ := (mixingRate_pos_lt_one positive hpos).1
  have row (i : V) : ∑ j, K i j = 1 := lazyKernel_row G D i
  have symm : K.IsSymm := lazyKernel_symm G D
  have col (j : V) : ∑ i, K i j = 1 := by
    simpa only [symm.apply j] using row j
  have one : ∑ j : V, (Pi.single v 1 : V → ℝ) j = 1 := by simp [Pi.single_apply]
  have oneSq : ∑ j : V, ((Pi.single v 1 : V → ℝ) j)^2 = 1 := by simp [Pi.single_apply]
  have norm0 : sqNorm f ≤ 1 := by
    unfold sqNorm f
    simp only [Pi.sub_apply, sub_sq, sum_add_distrib, sum_sub_distrib]
    have cross : ∑ j : V, 2 * (Pi.single v 1 : V → ℝ) j * (1/n) = 2 * (1/n) := by
      rw [← sum_mul, ← mul_sum, one, mul_one]
    rw [oneSq, cross]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    change 1 - 2*(1/n) + n*(1/n)^2 ≤ 1
    have eq : n * (1/n)^2 = 1/n := by field_simp
    rw [eq]
    linarith [show 0 ≤ 1/n by positivity]
  have center0 : ∑ j, f j = 0 := by
    simp only [f, Pi.sub_apply, sum_sub_distrib, one, sum_const, card_univ, nsmul_eq_mul]
    change 1 - n * (1/n) = 0
    field_simp
    ring
  have centered (s : ℕ) : ∑ j, (K^s).mulVec f j = 0 := by
    induction s with
    | zero => simpa using center0
    | succ s ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, sum_mulVec _ col, ih]
  have shrink (s : ℕ) : sqNorm ((K^s).mulVec f) ≤ (ρ^s)^2 := by
    induction s with
    | zero => simpa using norm0
    | succ s ih =>
      rw [pow_succ' K, ← Matrix.mulVec_mulVec]
      have step : sqNorm (K.mulVec ((K^s).mulVec f)) ≤
          ρ^2 * sqNorm ((K^s).mulVec f) :=
        lazyKernel_contract G positive hpos cap expands _ (centered s)
      exact step.trans (by
        rw [show (ρ^(s+1))^2 = ρ^2 * (ρ^s)^2 by rw [pow_succ' ρ s, mul_pow]]
        exact mul_le_mul_of_nonneg_left ih (sq_nonneg _))
  have uniform (s : ℕ) : (K^s).mulVec (fun _ ↦ 1/n) = (fun _ ↦ 1/n) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      funext i
      change (∑ j, K i j * (1/n)) = 1/n
      rw [← sum_mul, row, one_mul]
  have coord : (K^t).mulVec f u = (K^t) u v - 1/n := by
    simp only [f, Matrix.mulVec_sub, Matrix.mulVec_single_one, uniform, Pi.sub_apply, Matrix.col,
      Matrix.transpose_apply]
  have bound : ((K^t).mulVec f u)^2 ≤ (ρ^t)^2 := by
    apply le_trans _ (shrink t)
    exact single_le_sum (f := fun i ↦ ((K^t).mulVec f i)^2)
      (fun i _ ↦ sq_nonneg _) (mem_univ u)
  rw [coord] at bound
  apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hρ.le _)).mp
  simpa only [sq_abs] using bound

/-- The two-walk tail sum with the mixing hypothesis discharged by edge
expansion and the maximum degree bound. -/
theorem meeting_tail_sum_of_expansion [Nonempty V] {D : ℕ} {h : ℝ}
    (positive : 0 < D) (hpos : 0 < h) (cap : ∀ u, G.degree u ≤ D)
    (expands : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ (cutEdges G (S : Set V)).ncard)
    (u v : V) (m k : ℕ) :
    let K := lazyKernel G D
    let ρ := mixingRate D h
    (∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m,
      if k ≤ b ∨ k ≤ c then ∑ z, (K ^ b) u z * (K ^ c) v z else 0) ≤
      (m : ℝ) ^ 2 / Fintype.card V + 2 * (ρ ^ k / (1 - ρ)) * (1 / (1 - ρ)) := by
  obtain ⟨pos, lt⟩ := mixingRate_pos_lt_one positive hpos
  apply meeting_tail_sum_le (lazyKernel G D) (lazyKernel_symm G D) u v _ pos.le lt
  intro t
  have step := (le_abs_self _).trans (lazyKernel_pointwise_mixing G positive hpos cap expands t u v)
  linarith

end GraphKernel

/-- For the graphs in the window theorem, the original edge expansion
hypothesis supplies a uniform pointwise mixing estimate. -/
theorem Eligible.pointwise_mixing {n D m₀ : ℕ} {h η : ℝ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (eligible : Eligible H D h η m₀) (hpos : 0 < h)
    (t : ℕ) (u v : Fin n) :
    |(lazyKernel H D ^ t) u v - 1 / (n : ℝ)| ≤ mixingRate D h ^ t := by
  obtain ⟨_, _, _, degree, expands, _⟩ := eligible
  have nonempty : Nonempty (Fin n) := ⟨u⟩
  have pos : 0 < D := by have d := degree u; omega
  have cap (w : Fin n) : H.degree w ≤ D := by
    rw [← H.card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact (degree w).2
  have cut (S : Finset (Fin n)) (small : 2 * S.card ≤ Fintype.card (Fin n)) :
      h * (S.card : ℝ) ≤ (cutEdges H (S : Set (Fin n))).ncard := by
    have eq : (S : Set (Fin n)).ncard = S.card := Set.ncard_coe_finset S
    rw [← eq] at small ⊢
    exact expands S (by simpa using small)
  simpa only [Fintype.card_fin] using lazyKernel_pointwise_mixing H pos hpos cap cut t u v

end Erdos64.ExpanderExactCycles
