import Erdos64.ExpanderArcOccurrences

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical

open private sqNorm sum_mulVec lazyKernel_contract lazyKernel_nonneg from Erdos64.ExpanderMixing
open private twoWalkMean_product walkMean_const walkMean_mono from Erdos64.ExpanderWalkWindows

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem unit_sqNorm {a : V → ℝ} (bound : ∀ u, |a u| ≤ 1) :
    sqNorm a ≤ Fintype.card V := by
  calc
    _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum fun u _ ↦ by
      simpa using (sq_le_sq.mpr (by simpa using bound u) : a u ^ 2 ≤ (1:ℝ)^2)
    _ = _ := by simp

/-- The finite-graph spectral contraction for two bounded functions of
the facing endpoints. The bound is independent of the number of vertices. -/
theorem endpoint_covariance [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} {h : ℝ} (pos : 0 < D) (hp : 0 < h) (cap : ∀ z, G.degree z ≤ D)
    (expands : ∀ F : Finset V, 2*F.card ≤ Fintype.card V →
      h * (F.card : ℝ) ≤ (cutEdges G (F : Set V)).ncard)
    (a b : V → ℝ) (ha : ∀ u, a u ∈ Set.Icc 0 1) (hb : ∀ u, b u ∈ Set.Icc 0 1) (t : ℕ) :
    let K := lazyKernel G D
    let n : ℝ := Fintype.card V
    |(∑ u, a u * (K^t).mulVec b u)/n - ((∑ u, a u)/n)*((∑ u,b u)/n)| ≤ mixingRate D h ^ t := by
  let K := lazyKernel G D
  let ρ := mixingRate D h
  let n : ℝ := Fintype.card V
  let μ := (∑ u,b u)/n
  let c (u : V) := b u - μ
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  have hρ : 0 < ρ := (mixingRate_pos_lt_one pos hp).1
  have sumB : (∑ u,b u) ≤ n := by simpa [n] using sum_le_sum (s := (univ : Finset V)) (fun u _ ↦ (hb u).2)
  have μpos : 0 ≤ μ := div_nonneg (sum_nonneg (fun u _ ↦ (hb u).1)) hn.le
  have μle : μ ≤ 1 := (div_le_one hn).mpr sumB
  have c0 : ∑ u,c u = 0 := by simp [c,sum_sub_distrib,μ,n,hn.ne',mul_div_cancel₀,field]
  have hc : sqNorm c ≤ n := unit_sqNorm (fun u ↦ abs_le.mpr (by
    have := hb u; dsimp [c]; constructor <;> linarith [this.1,this.2]))
  have ha' : sqNorm a ≤ n := unit_sqNorm (fun u ↦ by simpa [abs_of_nonneg (ha u).1] using (ha u).2)
  have col (j : V) : ∑ i,K i j = 1 := by
    dsimp [K]
    simpa only [(lazyKernel_symm G D).apply j] using lazyKernel_row G D j
  have center (j : ℕ) : ∑ u,(K^j).mulVec c u = 0 := by
    induction j with
    | zero => simpa using c0
    | succ j ih => rw [pow_succ',← Matrix.mulVec_mulVec,sum_mulVec K col,ih]
  have shrink (j : ℕ) : sqNorm ((K^j).mulVec c) ≤ (ρ^j)^2 * n := by
    induction j with
    | zero => simpa using hc
    | succ j ih =>
      rw [pow_succ' K,← Matrix.mulVec_mulVec]
      exact (lazyKernel_contract G pos hp cap expands _ (center j)).trans
        (by calc
          ρ^2 * sqNorm ((K^j).mulVec c) ≤ ρ^2 * ((ρ^j)^2*n) := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
          _ = _ := by rw [pow_succ ρ]; ring)
  have constPow (j : ℕ) : (K^j).mulVec (fun _ ↦ μ) = fun _ ↦ μ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih]
      funext u
      simp [Matrix.mulVec,dotProduct,← sum_mul,K,lazyKernel_row]
  have split : (K^t).mulVec c = (K^t).mulVec b - (fun _ ↦ μ) := by
    change (K^t).mulVec (b - (fun _ ↦ μ)) = _
    rw [Matrix.mulVec_sub,constPow]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) a ((K^t).mulVec c)
  have square : (∑ u, a u * (K^t).mulVec c u)^2 ≤ (n * ρ^t)^2 :=
    cs.trans (by calc
      sqNorm a * sqNorm ((K^t).mulVec c) ≤ n * ((ρ^t)^2*n) :=
        mul_le_mul ha' (shrink t) (sum_nonneg fun _ _ ↦ sq_nonneg _) hn.le
      _ = _ := by ring)
  have absBound := (sq_le_sq.mp square)
  rw [abs_of_nonneg (mul_nonneg hn.le (pow_nonneg hρ.le t))] at absBound
  change |(∑ u,a u * (K^t).mulVec b u)/n - ((∑ u,a u)/n)*μ| ≤ _
  have eq : (∑ u,a u * (K^t).mulVec b u)/n - ((∑ u,a u)/n)*μ =
      (∑ u,a u * (K^t).mulVec c u)/n := by
    rw [split]
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,← sum_mul]
    ring
  rw [eq,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  simpa [mul_comm] using absBound

private theorem walkMean_gap (K : Matrix V V ℝ) (t m : ℕ) (u : V) (J : List V → ℝ) :
    walkMean K (t+m) u (fun ys ↦ J (ys.drop t)) = (K^t).mulVec (fun v ↦ walkMean K m v J) u := by
  induction t generalizing u with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_add,walkMean,pow_succ',← Matrix.mulVec_mulVec]
    simp only [List.drop_succ_cons,ih,Matrix.mulVec,dotProduct]

private theorem joint_window_factor (K : Matrix V V ℝ) (symm : K.IsSymm) (a t b : ℕ)
    (F J : List V → ℝ) :
    stationaryTraceMean K (a+(t+b)) (fun zs ↦ F (zs.take (a+1)) * J (zs.drop (a+t))) =
      (∑ u, walkMean K a u (fun xs ↦ F xs.reverse) *
        (K^t).mulVec (fun v ↦ walkMean K b v J) u) / Fintype.card V := by
  rw [stationaryTraceMean_cut K symm]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [← walkMean_gap,← twoWalkMean_product]
  unfold twoWalkMean
  simp only [walkMean_eq_sum_weight,List.tail_cons]
  apply sum_congr rfl
  intro l _
  congr 1
  apply sum_congr rfl
  intro r _
  have len : (List.ofFn l).reverse.length = a := by simp
  have take := List.take_of_length_le (l := (List.ofFn l).reverse) (show (List.ofFn l).reverse.length ≤ a+1 by omega)
  have drop := List.drop_eq_nil_of_le (as := (List.ofFn l).reverse) (show (List.ofFn l).reverse.length ≤ a+t by omega)
  simp [List.take_append,List.drop_append,len,List.reverse_cons,take,drop]

omit [DecidableEq V] in
private theorem stationary_left (K : Matrix V V ℝ) (symm : K.IsSymm) (a : ℕ) (F : List V → ℝ) :
    stationaryTraceMean K a F = (∑ u,walkMean K a u (fun xs ↦ F xs.reverse)) / Fintype.card V := by
  rw [← Nat.add_zero a,stationaryTraceMean_cut K symm]
  simp only [twoWalkMean,walkMean]
  congr 1
  apply sum_congr rfl
  intro u _
  simp [walkMean_eq_sum_weight,List.reverse_cons]

omit [DecidableEq V] in
private theorem stationary_right (K : Matrix V V ℝ) (symm : K.IsSymm) (b : ℕ) (J : List V → ℝ) :
    stationaryTraceMean K b J = (∑ u,walkMean K b u J)/Fintype.card V := by
  conv_lhs => rw [← Nat.zero_add b,stationaryTraceMean_cut K symm]
  simp [twoWalkMean,walkMean]

/-- Two disjoint trajectory windows with a gap of t steps have covariance
at most the t-th power of the expansion mixing rate, for arbitrary [0,1] scores. -/
theorem separated_window_covariance [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} {h : ℝ} (pos : 0 < D) (hp : 0 < h) (cap : ∀ z,G.degree z ≤ D)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V →
      h * (T.card : ℝ) ≤ (cutEdges G (T : Set V)).ncard) (a t b : ℕ) (F J : List V → ℝ)
    (hF : ∀ xs,F xs ∈ Set.Icc 0 1) (hJ : ∀ xs,J xs ∈ Set.Icc 0 1) :
    let K := lazyKernel G D
    |stationaryTraceMean K (a+(t+b)) (fun zs ↦ F (zs.take (a+1)) * J (zs.drop (a+t))) -
      stationaryTraceMean K a F * stationaryTraceMean K b J| ≤ mixingRate D h ^ t := by
  dsimp only
  let K := lazyKernel G D
  have bounded (m : ℕ) (u : V) (W : List V → ℝ) (hw : ∀ ys,W ys ∈ Set.Icc 0 1) :
      walkMean K m u W ∈ Set.Icc 0 1 := by
    constructor
    · rw [← walkMean_const K (lazyKernel_row G D) m u 0]
      exact walkMean_mono K (lazyKernel_nonneg G pos cap) (fun ys _ ↦ (hw ys).1)
    · rw [← walkMean_const K (lazyKernel_row G D) m u 1]
      exact walkMean_mono K (lazyKernel_nonneg G pos cap) (fun ys _ ↦ (hw ys).2)
  rw [joint_window_factor _ (lazyKernel_symm G D),stationary_left _ (lazyKernel_symm G D) a,
    stationary_right _ (lazyKernel_symm G D) b]
  exact endpoint_covariance G pos hp cap expands _ _ (fun u ↦ bounded a u _ (fun ys ↦ hF ys.reverse))
    (fun u ↦ bounded b u J hJ) t

private theorem stationary_prefix (K : Matrix V V ℝ) (symm : K.IsSymm)
    (row : ∀ u, ∑ v,K u v = 1) (a b : ℕ) (F : List V → ℝ) :
    stationaryTraceMean K (a+b) (fun zs ↦ F (zs.take (a+1))) = stationaryTraceMean K a F := by
  have eq := joint_window_factor K symm a 0 b F (fun _ ↦ 1)
  simpa only [zero_add,mul_one,walkMean_const K row,pow_zero,Matrix.one_mulVec,
    stationary_left K symm a F] using eq

private theorem stationary_suffix (K : Matrix V V ℝ) (symm : K.IsSymm)
    (row : ∀ u, ∑ v,K u v = 1) (a b : ℕ) (J : List V → ℝ) :
    stationaryTraceMean K (a+b) (fun zs ↦ J (zs.drop a)) = stationaryTraceMean K b J := by
  have eq := joint_window_factor K symm a 0 b (fun _ ↦ 1) J
  simpa only [zero_add,Nat.add_zero,one_mul,walkMean_const K row,pow_zero,Matrix.one_mulVec,
    stationary_right K symm b J] using eq

def traceWindow {V : Type*} (j w : ℕ) (zs : List V) : List V := (zs.drop j).take (w+1)

theorem stationary_window (K : Matrix V V ℝ) (symm : K.IsSymm)
    (row : ∀ u, ∑ v,K u v = 1) {j w N : ℕ} (room : j+w ≤ N) (F : List V → ℝ) :
    stationaryTraceMean K N (fun zs ↦ F (traceWindow j w zs)) = stationaryTraceMean K w F := by
  have eq := stationary_suffix K symm row j (w+(N-(j+w))) (fun ys ↦ F (ys.take (w+1)))
  rw [stationary_prefix K symm row] at eq
  rwa [show j+(w+(N-(j+w))) = N by omega] at eq

private theorem traceWindow_prefix {V : Type*} (zs : List V) (j w : ℕ) :
    traceWindow j w (zs.take (j+w+1)) = traceWindow j w zs := by
  simp [traceWindow,List.drop_take,List.take_take,Nat.add_assoc]

/-- Covariance on one longer stationary trajectory, allowing arbitrary time
offsets before, between and after the two observed windows. -/
theorem traceWindow_covariance [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} {h : ℝ} (pos : 0 < D) (hp : 0 < h) (cap : ∀ z,G.degree z ≤ D)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V →
      h * (T.card : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    {i j a b N : ℕ} (gap : i+a ≤ j) (room : j+b ≤ N) (F J : List V → ℝ)
    (hF : ∀ xs,F xs ∈ Set.Icc 0 1) (hJ : ∀ xs,J xs ∈ Set.Icc 0 1) :
    let K := lazyKernel G D
    |stationaryTraceMean K N (fun zs ↦ F (traceWindow i a zs) * J (traceWindow j b zs)) -
      stationaryTraceMean K a F * stationaryTraceMean K b J| ≤ mixingRate D h ^ (j-(i+a)) := by
  dsimp only
  let K := lazyKernel G D
  have est := separated_window_covariance G pos hp cap expands (i+a) (j-(i+a)) (N-j)
    (fun zs ↦ F (traceWindow i a zs)) (fun zs ↦ J (zs.take (b+1)))
    (fun zs ↦ hF _) (fun zs ↦ hJ _)
  dsimp only at est
  rw [stationary_window K (lazyKernel_symm G D) (lazyKernel_row G D) le_rfl F] at est
  have suff := stationary_prefix K (lazyKernel_symm G D) (lazyKernel_row G D) b (N-j-b) J
  rw [show b+(N-j-b) = N-j by omega] at suff
  dsimp only [K] at suff
  simp only [traceWindow_prefix,show i+a+(j-(i+a)+(N-j)) = N by omega,
    show i+a+(j-(i+a)) = j by omega,suff] at est
  exact est

private theorem right_covariance_sum (I : Finset ℕ) (i w : ℕ) {ρ : ℝ} (pos : 0 ≤ ρ) (lt : ρ < 1)
    (c : ℕ → ℝ) (near : ∀ j ∈ I, i ≤ j → c j ≤ 1)
    (far : ∀ j ∈ I, i+w ≤ j → c j ≤ ρ^(j-(i+w))) :
    ∑ j ∈ I.filter (i ≤ ·), c j ≤ w + 1/(1-ρ) := by
  classical
  let U := I.filter (i ≤ ·)
  let A := U.filter (· < i+w)
  let B := U.filter (fun j ↦ ¬j < i+w)
  have ca : A.card ≤ w := by
    have sub : A ⊆ Ico i (i+w) := by
      intro j hj
      exact mem_Ico.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
    simpa using card_le_card sub
  have sa : ∑ j ∈ A,c j ≤ w := by
    calc
      _ ≤ ∑ _ ∈ A,(1:ℝ) := sum_le_sum (fun j hj ↦
        near j (mem_filter.mp (mem_filter.mp hj).1).1 (mem_filter.mp (mem_filter.mp hj).1).2)
      _ ≤ _ := by simpa using (Nat.cast_le.mpr ca : (A.card:ℝ) ≤ w)
  let g (j : ℕ) := j-(i+w)
  have inj : Set.InjOn g B := by
    intro a ha b hb eq
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    dsimp [g] at eq
    omega
  let R := (B.image g).sup id + 1
  have sb : ∑ j ∈ B,c j ≤ 1/(1-ρ) := by
    calc
      _ ≤ ∑ j ∈ B,ρ^(g j) := sum_le_sum fun j hj ↦
        far j (mem_filter.mp (mem_filter.mp hj).1).1 (Nat.le_of_not_lt (mem_filter.mp hj).2)
      _ = ∑ t ∈ B.image g,ρ^t := (sum_image inj).symm
      _ ≤ ∑ t ∈ range R,ρ^t := sum_le_sum_of_subset_of_nonneg
        (fun t ht ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))) (fun _ _ _ ↦ by positivity)
      _ ≤ 1/(1-ρ) := by
        rw [le_div_iff₀ (sub_pos.mpr lt),geom_sum_mul_neg]
        linarith [pow_nonneg pos R]
  exact (sum_filter_add_sum_filter_not U (· < i+w) c ▸ add_le_add sa sb :
    ∑ j ∈ U,c j ≤ _)

private theorem covariance_double_sum (I : Finset ℕ) (w : ℕ) {ρ : ℝ} (pos : 0 ≤ ρ) (lt : ρ < 1)
    (C : ℕ → ℕ → ℝ) (symm : ∀ i j,C i j = C j i) (nn : ∀ i j,0 ≤ C i j)
    (near : ∀ i ∈ I,∀ j ∈ I,C i j ≤ 1)
    (far : ∀ i ∈ I,∀ j ∈ I,i+w ≤ j → C i j ≤ ρ^(j-(i+w))) :
    ∑ i ∈ I, ∑ j ∈ I,C i j ≤ 2 * I.card * (w + 1/(1-ρ)) := by
  classical
  let U (i j : ℕ) := if i ≤ j then C i j else 0
  have rows : ∑ i ∈ I,∑ j ∈ I,U i j ≤ I.card * (w + 1/(1-ρ)) := by
    calc
      _ ≤ ∑ _ ∈ I,((w:ℝ) + 1/(1-ρ)) := sum_le_sum (fun i hi ↦ by
        simp only [U,← sum_filter]
        exact right_covariance_sum I i w pos lt _ (fun j hj _ ↦ near i hi j hj) (far i hi))
      _ = _ := by simp; ring
  have both : ∑ i ∈ I,∑ j ∈ I,C i j ≤ ∑ i ∈ I,∑ j ∈ I,(U i j + U j i) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    rcases lt_trichotomy i j with less | rfl | more
    · simp [U,less.le,not_le.mpr less]
    · simp [U,nn]
    · simp [U,more.le,not_le.mpr more,symm i j]
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun i j ↦ U j i)] at both
  linarith

omit [Fintype V] [DecidableEq V] in
private theorem weight_nonneg {K : Matrix V V ℝ} (nn : ∀ u v,0 ≤ K u v) (zs : List V) :
    0 ≤ walkWeight K zs := by
  induction zs with
  | nil => simp [walkWeight]
  | cons u zs ih =>
    cases zs with
    | nil => simp [walkWeight]
    | cons v zs => exact mul_nonneg (nn u v) ih

omit [DecidableEq V] in
private theorem stationary_mono {K : Matrix V V ℝ} (nn : ∀ u v,0 ≤ K u v)
    (N : ℕ) {F J : List V → ℝ} (le : ∀ zs,F zs ≤ J zs) :
    stationaryTraceMean K N F ≤ stationaryTraceMean K N J :=
  div_le_div_of_nonneg_right (sum_le_sum (fun _ _ ↦
    mul_le_mul_of_nonneg_left (le _) (weight_nonneg nn _))) (Nat.cast_nonneg _)

omit [DecidableEq V] in
private theorem stationary_const [Nonempty V] {K : Matrix V V ℝ} (symm : K.IsSymm)
    (row : ∀ u,∑ v,K u v = 1) (N : ℕ) (c : ℝ) : stationaryTraceMean K N (fun _ ↦ c) = c := by
  rw [stationary_right K symm]
  simp only [walkMean_const K row,sum_const,card_univ,nsmul_eq_mul]
  field_simp

omit [DecidableEq V] in
private theorem stationary_unit [Nonempty V] {K : Matrix V V ℝ} (nn : ∀ u v,0 ≤ K u v)
    (symm : K.IsSymm) (row : ∀ u,∑ v,K u v = 1) (N : ℕ) {F : List V → ℝ}
    (bound : ∀ zs,F zs ∈ Set.Icc 0 1) : stationaryTraceMean K N F ∈ Set.Icc 0 1 := by
  constructor
  · rw [← stationary_const symm row N 0]; exact stationary_mono nn N fun zs ↦ (bound zs).1
  · rw [← stationary_const symm row N 1]; exact stationary_mono nn N fun zs ↦ (bound zs).2

omit [DecidableEq V] in
private theorem stationary_center [Nonempty V] {K : Matrix V V ℝ} (symm : K.IsSymm)
    (row : ∀ u,∑ v,K u v = 1) (N : ℕ) (F J : List V → ℝ) (μ : ℝ)
    (hf : stationaryTraceMean K N F = μ) (hj : stationaryTraceMean K N J = μ) :
    stationaryTraceMean K N (fun zs ↦ (F zs-μ)*(J zs-μ)) =
      stationaryTraceMean K N (fun zs ↦ F zs * J zs) - μ^2 := by
  have mass := stationary_const symm row N (1:ℝ)
  unfold stationaryTraceMean at *
  simp only [mul_one] at mass
  simp only [sub_mul,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul] at *
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hn] at hf hj mass ⊢
  simp_rw [show ∀ w j : ℝ,μ * w * j = μ * (w * j) by intros; ring]
  rw [← mul_sum,hj,hf,mass]
  nlinarith

/-- Variance of the sum of translated bounded window scores on the very same
stationary trace. The time set need not be an interval. -/
theorem stationary_window_variance [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} {h : ℝ} (pos : 0 < D) (hp : 0 < h) (cap : ∀ z,G.degree z ≤ D)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V →
      h * (T.card : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (N w : ℕ) (I : Finset ℕ) (room : ∀ i ∈ I,i+w ≤ N)
    (F : List V → ℝ) (bound : ∀ zs,F zs ∈ Set.Icc 0 1) :
    let K := lazyKernel G D
    let μ := stationaryTraceMean K w F
    stationaryTraceMean K N (fun zs ↦ ((∑ i ∈ I,F (traceWindow i w zs)) - I.card*μ)^2)
      ≤ 2*I.card*(w + 1/(1-mixingRate D h)) := by
  let K := lazyKernel G D
  let μ := stationaryTraceMean K w F
  let X (i : ℕ) (zs : List V) := F (traceWindow i w zs)
  let C (i j : ℕ) := stationaryTraceMean K N (fun zs ↦ X i zs * X j zs) - μ^2
  have mu := stationary_unit (lazyKernel_nonneg G pos cap) (lazyKernel_symm G D) (lazyKernel_row G D) w bound
  change μ ∈ Set.Icc 0 1 at mu
  have mean (i) (hi : i ∈ I) : stationaryTraceMean K N (X i) = μ :=
    stationary_window K (lazyKernel_symm G D) (lazyKernel_row G D) (room _ hi) F
  have near (i j) : |C i j| ≤ 1 := by
    have both := stationary_unit (lazyKernel_nonneg G pos cap) (lazyKernel_symm G D) (lazyKernel_row G D)
      N (F := fun zs ↦ X i zs * X j zs) (fun zs ↦ ⟨mul_nonneg (bound _).1 (bound _).1,
        mul_le_one₀ (bound _).2 (bound _).1 (bound _).2⟩)
    dsimp only [C]; apply abs_le.mpr
    constructor <;> nlinarith [both.1,both.2,mu.1,mu.2,mul_nonneg mu.1 (sub_nonneg.mpr mu.2),sq_nonneg μ]
  have symm (i j) : |C i j| = |C j i| := by simp [C,mul_comm]
  have far (i) (_ : i ∈ I) (j) (hj : j ∈ I) (gap : i+w ≤ j) :
      |C i j| ≤ mixingRate D h ^ (j-(i+w)) := by
    simpa only [C,X,μ,K,pow_two] using traceWindow_covariance G pos hp cap expands gap (room j hj) F F bound bound
  have rate := mixingRate_pos_lt_one pos hp
  have total := covariance_double_sum I w rate.1.le rate.2 (fun i j ↦ |C i j|)
    symm (fun _ _ ↦ abs_nonneg _) (fun i _ j _ ↦ near i j) far
  have expand (zs : List V) : ((∑ i ∈ I,X i zs) - I.card*μ)^2 =
      ∑ i ∈ I,∑ j ∈ I,(X i zs-μ)*(X j zs-μ) := by
    rw [← sum_mul_sum,pow_two,sum_sub_distrib]
    simp
  change stationaryTraceMean K N (fun zs ↦ ((∑ i ∈ I,X i zs)-I.card*μ)^2) ≤ _
  simp_rw [expand,stationaryTraceMean_sum]
  apply le_trans _ total
  exact sum_le_sum (fun i hi ↦ sum_le_sum (fun j hj ↦
    (stationary_center (lazyKernel_symm G D) (lazyKernel_row G D) N (X i) (X j) μ
      (mean i hi) (mean j hj)).le.trans (le_abs_self _)))

omit [DecidableEq V] in
private theorem stationary_scale (K : Matrix V V ℝ) (N : ℕ) (c : ℝ) (F : List V → ℝ) :
    stationaryTraceMean K N (fun zs ↦ c * F zs) = c * stationaryTraceMean K N F := by
  unfold stationaryTraceMean
  simp_rw [mul_left_comm (walkWeight K _) c]
  rw [← mul_sum,mul_div_assoc]

/-- A Chebyshev bound on the lower tail, with all constants shared across time
sets and scores of the same width and mean lower bound. -/
theorem window_shortfall_bound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} {h : ℝ} (pos : 0 < D) (hp : 0 < h) (cap : ∀ z,G.degree z ≤ D)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V →
      h * (T.card : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (N w : ℕ) (I : Finset ℕ) (room : ∀ i ∈ I,i+w ≤ N) (ne : I.Nonempty)
    (F : List V → ℝ) (bound : ∀ zs,F zs ∈ Set.Icc 0 1)
    {ε : ℝ} (ep : 0 < ε) (lower : ε ≤ stationaryTraceMean (lazyKernel G D) w F) :
    stationaryTraceMean (lazyKernel G D) N (fun zs ↦ eventIndicator
      ((∑ i ∈ I,F (traceWindow i w zs)) < ε * I.card / 2)) ≤
        (8*(w + 1/(1-mixingRate D h))) / (ε^2 * I.card) := by
  let K := lazyKernel G D
  let μ := stationaryTraceMean K w F
  let m : ℝ := I.card
  have mp : 0 < m := by dsimp [m]; exact_mod_cast card_pos.mpr ne
  let X (zs : List V) := ∑ i ∈ I,F (traceWindow i w zs)
  have point (zs : List V) : (ε*m/2)^2 * eventIndicator (X zs < ε*m/2) ≤ (X zs - m*μ)^2 := by
    by_cases bad : X zs < ε*m/2
    · simp only [eventIndicator,if_pos bad,mul_one]
      have le : ε*m/2 ≤ m*μ-X zs := by nlinarith [mul_le_mul_of_nonneg_left lower mp.le]
      nlinarith [pow_le_pow_left₀ (by positivity) le 2]
    · simp [eventIndicator,bad,sq_nonneg]
  have loss := stationary_mono (lazyKernel_nonneg G pos cap) N point
  rw [stationary_scale] at loss
  have var := stationary_window_variance G pos hp cap expands N w I room F bound
  have est := loss.trans var
  change _ * stationaryTraceMean K N _ ≤ 2*m*_ at est
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos ep) mp)).mpr
  have hh := mul_le_mul_of_nonneg_right est (by positivity : (0:ℝ) ≤ 4/m)
  change (stationaryTraceMean K N (fun zs ↦ eventIndicator (X zs < ε*m/2))) * (ε^2 * m) ≤ _
  convert hh using 1 <;> field_simp [mp.ne'] <;> ring_nf

/-- The finite-window short-arc indicators on a single stationary trajectory
concentrate, separately for every increment with the same constant. -/
theorem exists_concentrated_arc_windows {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hp : 0 < h) (epos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, ∀ N (I : Finset ℕ), I.Nonempty → (∀ j ∈ I,j+(k+(B+k)) ≤ N) →
        let w := k+(B+k)
        stationaryTraceMean (lazyKernel (H (f i)) D) N (fun zs ↦ eventIndicator
          ((∑ j ∈ I,eventIndicator (ArcAtTime (H (f i)) B s k k (traceWindow j w zs))) < ε*I.card/2)) ≤
            (8*((w:ℝ) + 1/(1-mixingRate D h))) / (ε^2 * I.card) := by
  classical
  obtain ⟨f,S,B,ε,mono,ne,gcd,sp,pos,all⟩ := exists_positive_arc_occurrence H hp epos orders eligible
  have dpos : 0 < D := by
    have bound := (eligible 0).2.2.2.1 (Classical.arbitrary (Fin (n 0)))
    omega
  refine ⟨f,S,B,ε,mono,ne,gcd,sp,pos,fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro s hs N I ine room
  have cap (z) : (H (f i)).degree z ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact ((eligible (f i)).2.2.2.1 z).2
  apply window_shortfall_bound _ dpos hp cap _ N _ I room ine _ _ pos (hi s hs k k le_rfl le_rfl)
  · intro T small
    simpa only [Set.ncard_coe_finset] using (eligible (f i)).2.2.2.2.1 (T : Set _)
      (by simpa only [Set.ncard_coe_finset,Fintype.card_fin] using small)
  · intro zs
    unfold eventIndicator; split <;> constructor <;> norm_num

omit [DecidableEq V] in
/-- A finite union bound for scores on a single uniform stationary path. -/
theorem stationary_union_bound {ι : Type*} (K : Matrix V V ℝ) (nn : ∀ u v,0 ≤ K u v)
    (N : ℕ) (L : Finset ι) (Bad : ι → List V → Prop) :
    stationaryTraceMean K N (fun zs ↦ eventIndicator (∃ j ∈ L,Bad j zs)) ≤
      ∑ j ∈ L, stationaryTraceMean K N (fun zs ↦ eventIndicator (Bad j zs)) := by
  classical
  rw [← stationaryTraceMean_sum]
  apply stationary_mono nn
  intro zs
  have nonneg (j) : 0 ≤ eventIndicator (Bad j zs) := by unfold eventIndicator; split <;> norm_num
  by_cases any : ∃ j ∈ L,Bad j zs
  · obtain ⟨j,hj,hit⟩ := any
    have le := single_le_sum (s := L) (f := fun a ↦ eventIndicator (Bad a zs)) (fun a _ ↦ nonneg a) hj
    simpa [eventIndicator,hit,show ∃ j ∈ L,Bad j zs from ⟨j,hj,hit⟩] using le
  · simpa only [eventIndicator,if_neg any] using (sum_nonneg (s := L) (fun j _ ↦ nonneg j))

/-- All increments and a finite family of observation intervals on the same
path. The right side tends to zero for fixed k and finitely many growing intervals. -/
theorem exists_joint_arc_window_bound {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hp : 0 < h) (epos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S,0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ (N : ℕ) (periods : Finset (Finset ℕ)), (∀ I ∈ periods,I.Nonempty) →
        (∀ I ∈ periods,∀ j ∈ I,j+(k+(B+k)) ≤ N) →
        let w := k+(B+k)
        stationaryTraceMean (lazyKernel (H (f i)) D) N (fun zs ↦ eventIndicator
          (∃ s ∈ S,∃ I ∈ periods,
            (∑ j ∈ I,eventIndicator (ArcAtTime (H (f i)) B s k k (traceWindow j w zs))) < ε*I.card/2)) ≤
          S.card * ∑ I ∈ periods,(8*((w:ℝ) + 1/(1-mixingRate D h))) / (ε^2 * I.card) := by
  classical
  obtain ⟨f,S,B,ε,mono,ne,gcd,sp,pos,all⟩ := exists_concentrated_arc_windows H hp epos orders eligible
  refine ⟨f,S,B,ε,mono,ne,gcd,sp,pos,fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro N periods pne room
  dsimp only
  let G := H (f i)
  have cap (z) : G.degree z ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact ((eligible (f i)).2.2.2.1 z).2
  have dp : 0 < D := by
    have := (eligible 0).2.2.2.1 (Classical.arbitrary (Fin (n 0)))
    omega
  let bad (s : ℕ) (I : Finset ℕ) (zs : List (Fin (n (f i)))) :=
    (∑ j ∈ I,eventIndicator (ArcAtTime G B s k k (traceWindow j (k+(B+k)) zs))) < ε*I.card/2
  have nn := lazyKernel_nonneg G dp cap
  apply (stationary_union_bound _ nn N S (fun s zs ↦ ∃ I ∈ periods,bad s I zs)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  exact (stationary_union_bound _ nn N periods (bad s)).trans
    (sum_le_sum (fun I hI ↦ hi s hs N I (pne I hI) (room I hI)))

end Erdos64.ExpanderExactCycles
