import Erdos64.ExpanderDegreeContraction
import Erdos64.ExpanderDegreeStationaryWindows
import Erdos64.ExpanderWindowCovariance

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset Filter Topology
open scoped Classical
open private twoWalkMean_product walkMean_const walkMean_mono walkMean_add walkMean_scale walkMean_sum
  from Erdos64.ExpanderWalkWindows
open private walkMean_gap traceWindow_prefix covariance_double_sum from Erdos64.ExpanderWindowCovariance

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Uniform covariance bound for two endpoint scores in the stationary
degree law. The contraction on its centered subspace uses volume expansion. -/
theorem degree_endpoint_covariance [Nonempty V] {h : ℝ}
    (hp : 0 < h) (pos : ∀ u, 0 < G.degree u)
    (expands : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (a b : V → ℝ) (ha : ∀ u, a u ∈ Set.Icc 0 1) (hb : ∀ u, b u ∈ Set.Icc 0 1)
    (t : ℕ) :
    |(∑ u, degreeMass G u * (a u * (halfLazy G ^ t).mulVec b u)) -
        (∑ u, degreeMass G u * a u) * (∑ u, degreeMass G u * b u)| ≤
      (Real.sqrt (degreeRate h))^t := by
  let d (u : V) : ℝ := G.degree u
  let M := volume G
  let K := halfLazy G
  let μ := ∑ u, degreeMass G u * b u
  let c : V → ℝ := fun u ↦ b u - μ
  let f := (K^t).mulVec c
  have ν : 0 < M := sum_pos (fun u _ ↦ by exact_mod_cast pos u) univ_nonempty
  have nn (u : V) : 0 ≤ degreeMass G u := div_nonneg (Nat.cast_nonneg _) ν.le
  have bounds : 0 ≤ μ ∧ μ ≤ 1 := by
    refine ⟨sum_nonneg (fun u _ ↦ mul_nonneg (nn u) (hb u).1),?_⟩
    rw [← degreeMass_sum G ν]
    exact sum_le_sum fun u _ ↦ mul_le_of_le_one_right (nn u) (hb u).2
  have mulμ : M * μ = ∑ u, d u * b u := by
    unfold μ
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    change M * (d u / M * b u) = d u * b u
    field_simp
  have center : ∑ u, d u * c u = 0 := by
    simp only [c,mul_sub,sum_sub_distrib,← sum_mul]
    change (∑ u, d u * b u) - M * μ = 0
    rw [mulμ,sub_self]
  have sqBound (x : V → ℝ) (bound : ∀ u, |x u| ≤ 1) : degreeSq G x ≤ M := by
    apply sum_le_sum
    intro u _
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      simpa using (sq_le_sq.mpr (by simpa using bound u) : x u ^ 2 ≤ (1 : ℝ)^2))
  have A : degreeSq G a ≤ M := sqBound a fun u ↦ by
    simpa [abs_of_nonneg (ha u).1] using (ha u).2
  have C : degreeSq G c ≤ M := sqBound c fun u ↦ abs_le.mpr (by
    have h := hb u
    dsimp [c]
    constructor <;> linarith [h.1,h.2,bounds.1,bounds.2])
  have rate := degreeRate_bounds hp
  have P : degreeSq G f ≤ degreeRate h ^ t * M :=
    (degree_sq_power G hp pos expands c center t).2.trans
      (mul_le_mul_of_nonneg_left C (pow_nonneg rate.1.le _))
  have CS : (∑ u, d u * (a u * f u))^2 ≤ degreeSq G a * degreeSq G f :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (fun u _ ↦ mul_nonneg (Nat.cast_nonneg (G.degree u)) (sq_nonneg _))
      (fun u _ ↦ mul_nonneg (Nat.cast_nonneg (G.degree u)) (sq_nonneg _))
      (fun u _ ↦ by change (d u * (a u * f u))^2 = (d u * a u^2) * (d u * f u^2); ring)
  have sq : (∑ u, d u * (a u * f u))^2 ≤ (M * Real.sqrt (degreeRate h)^t)^2 := by
    refine CS.trans ((mul_le_mul A P (sum_nonneg fun u _ ↦
      mul_nonneg (Nat.cast_nonneg (G.degree u)) (sq_nonneg _)) ν.le).trans_eq ?_)
    rw [mul_pow,← pow_mul,show t * 2 = 2 * t by omega,pow_mul,Real.sq_sqrt rate.1.le]
    ring
  have absBound := sq_le_sq.mp sq
  rw [abs_of_nonneg (mul_nonneg ν.le (pow_nonneg (Real.sqrt_nonneg _) _))] at absBound
  have constant (j : ℕ) : (K^j).mulVec (fun _ ↦ μ) = fun _ ↦ μ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih]
      funext u
      change (∑ v, halfLazy G u v * μ) = μ
      rw [← sum_mul,halfLazy_row G u (pos u),one_mul]
  have split : f = (K^t).mulVec b - (fun _ ↦ μ) := by
    change (K^t).mulVec (b - (fun _ ↦ μ)) = _
    rw [Matrix.mulVec_sub,constant]
  have normalized : (∑ u, degreeMass G u * (a u * f u)) = (∑ u, d u * (a u * f u))/M := by
    rw [sum_div]
    apply sum_congr rfl
    intro u _
    change d u / M * (a u * f u) = _
    ring
  change |(∑ u, degreeMass G u * (a u * (K^t).mulVec b u)) -
    (∑ u, degreeMass G u * a u) * μ| ≤ _
  have centered : (∑ u, degreeMass G u * (a u * (K^t).mulVec b u)) -
      (∑ u, degreeMass G u * a u) * μ = ∑ u, degreeMass G u * (a u * f u) := by
    rw [split]
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib]
    rw [sum_mul]
    congr 1
    apply sum_congr rfl
    intro u _
    ring
  rw [centered,normalized,abs_div,abs_of_pos ν,div_le_iff₀ ν,mul_comm]
  exact absBound

section Reversible

variable {π : V → ℝ} {K : Matrix V V ℝ} (bal : Balanced π K)

include bal

private theorem weighted_joint_window (a t b : ℕ) (F J : List V → ℝ) :
    weightedTraceMean π K (a+(t+b)) (fun zs ↦ F (zs.take (a+1)) * J (zs.drop (a+t))) =
      ∑ u, π u * (walkMean K a u (fun xs ↦ F xs.reverse) *
        (K^t).mulVec (fun v ↦ walkMean K b v J) u) := by
  rw [weightedTraceMean_cut _ K bal]
  apply sum_congr rfl
  intro u _
  congr 1
  rw [← walkMean_gap,← twoWalkMean_product]
  unfold twoWalkMean
  simp only [walkMean_eq_sum_weight,List.tail_cons]
  apply sum_congr rfl
  intro l _
  congr 1
  apply sum_congr rfl
  intro r _
  have len : (List.ofFn l).reverse.length = a := by simp
  have take := List.take_of_length_le (l := (List.ofFn l).reverse)
    (show (List.ofFn l).reverse.length ≤ a+1 by omega)
  have drop := List.drop_eq_nil_of_le (as := (List.ofFn l).reverse)
    (show (List.ofFn l).reverse.length ≤ a+t by omega)
  simp [List.take_append,List.drop_append,len,List.reverse_cons,take,drop]

omit [DecidableEq V] in
private theorem weighted_left (a : ℕ) (F : List V → ℝ) :
    weightedTraceMean π K a F = ∑ u, π u * walkMean K a u (fun xs ↦ F xs.reverse) := by
  conv_lhs => rw [← Nat.add_zero a,weightedTraceMean_cut _ K bal]
  simp only [twoWalkMean,walkMean]
  apply sum_congr rfl
  intro u _
  simp [walkMean_eq_sum_weight,List.reverse_cons]

private theorem weighted_prefix (row : ∀ u, ∑ v,K u v = 1) (a b : ℕ) (F : List V → ℝ) :
    weightedTraceMean π K (a+b) (fun zs ↦ F (zs.take (a+1))) = weightedTraceMean π K a F := by
  have eq := weighted_joint_window bal a 0 b F (fun _ ↦ 1)
  simpa only [zero_add,mul_one,walkMean_const K row,pow_zero,Matrix.one_mulVec,
    weighted_left bal a F] using eq

private theorem weighted_suffix (row : ∀ u, ∑ v,K u v = 1) (a b : ℕ) (J : List V → ℝ) :
    weightedTraceMean π K (a+b) (fun zs ↦ J (zs.drop a)) = weightedTraceMean π K b J := by
  have eq := weighted_joint_window bal a 0 b (fun _ ↦ 1) J
  simpa only [zero_add,Nat.add_zero,one_mul,walkMean_const K row,pow_zero,Matrix.one_mulVec,
    weightedTraceMean] using eq

theorem weighted_window (row : ∀ u, ∑ v,K u v = 1) {j w N : ℕ} (room : j+w ≤ N)
    (F : List V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ F (traceWindow j w zs)) = weightedTraceMean π K w F := by
  have eq := weighted_suffix bal row j (w+(N-(j+w))) (fun ys ↦ F (ys.take (w+1)))
  rw [weighted_prefix bal row] at eq
  rwa [show j+(w+(N-(j+w))) = N by omega] at eq

/-- Two sampled positions of one stationary trajectory have joint weight
`π x * K^(j-i) x y`. The score may depend on both vertices. -/
theorem weighted_lag_score (row : ∀ u, ∑ v,K u v = 1) {i j N : ℕ}
    (order : i ≤ j) (inside : j ≤ N) (F : V → V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ (zs[i]?).elim 0 fun x ↦ (zs[j]?).elim 0 (F x)) =
      ∑ x, π x * ∑ y, (K^(j-i)) x y * F x y := by
  classical
  have shift := weighted_suffix bal row i (N-i)
    (fun zs ↦ zs.head?.elim 0 fun x ↦ (zs[j-i]?).elim 0 (F x))
  simp only [show i+(N-i) = N by omega,List.head?_eq_getElem?,List.getElem?_drop,
    Nat.add_zero, show i+(j-i) = j by omega] at shift
  rw [shift]
  unfold weightedTraceMean
  apply sum_congr rfl
  intro x _
  congr 1
  trans walkMean K (N-i) x (fun zs ↦ (zs[j-i]?).elim 0 (F x))
  · simp only [walkMean_eq_sum_weight,List.getElem?_cons_zero,Option.elim_some]
  have score (zs : List V) : (zs[j-i]?).elim 0 (F x) =
      ∑ y, F x y * eventIndicator (zs[j-i]? = some y) := by
    cases e : zs[j-i]? with
    | none => simp [eventIndicator]
    | some y => simp [eventIndicator,mul_ite]
  simp_rw [score,walkMean_sum,walkMean_scale,walkMean_vertex _ row (by omega : j-i ≤ N-i)]
  exact sum_congr rfl fun y _ ↦ mul_comm _ _

end Reversible

theorem degree_separated_covariance [Nonempty V] {h : ℝ}
    (hp : 0 < h) (pos : ∀ u, 0 < G.degree u)
    (expands : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (a t b : ℕ) (F J : List V → ℝ)
    (hF : ∀ xs, F xs ∈ Set.Icc 0 1) (hJ : ∀ xs, J xs ∈ Set.Icc 0 1) :
    let K := halfLazy G
    let π := degreeMass G
    |weightedTraceMean π K (a+(t+b)) (fun zs ↦ F (zs.take (a+1)) * J (zs.drop (a+t))) -
      weightedTraceMean π K a F * weightedTraceMean π K b J| ≤ (Real.sqrt (degreeRate h))^t := by
  dsimp only
  let K := halfLazy G
  have bounded (m : ℕ) (u : V) (W : List V → ℝ) (hw : ∀ ys, W ys ∈ Set.Icc 0 1) :
      walkMean K m u W ∈ Set.Icc 0 1 := by
    constructor
    · rw [← walkMean_const K (fun w ↦ halfLazy_row G w (pos w)) m u 0]
      exact walkMean_mono K (halfLazy_nonneg G) (fun ys _ ↦ (hw ys).1)
    · rw [← walkMean_const K (fun w ↦ halfLazy_row G w (pos w)) m u 1]
      exact walkMean_mono K (halfLazy_nonneg G) (fun ys _ ↦ (hw ys).2)
  rw [weighted_joint_window (halfLazy_balanced G pos),weighted_left (halfLazy_balanced G pos) a]
  exact degree_endpoint_covariance G hp pos expands _ _ (fun u ↦ bounded a u _ (fun ys ↦ hF ys.reverse))
    (fun u ↦ bounded b u J hJ) t

theorem degree_traceWindow_covariance [Nonempty V] {h : ℝ}
    (hp : 0 < h) (pos : ∀ u, 0 < G.degree u)
    (expands : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    {i j a b N : ℕ} (gap : i+a ≤ j) (room : j+b ≤ N) (F J : List V → ℝ)
    (hF : ∀ xs, F xs ∈ Set.Icc 0 1) (hJ : ∀ xs, J xs ∈ Set.Icc 0 1) :
    let K := halfLazy G
    let π := degreeMass G
    |weightedTraceMean π K N (fun zs ↦ F (traceWindow i a zs) * J (traceWindow j b zs)) -
      weightedTraceMean π K a F * weightedTraceMean π K b J| ≤ (Real.sqrt (degreeRate h))^(j-(i+a)) := by
  dsimp only
  have bal := halfLazy_balanced G pos
  have row := fun w ↦ halfLazy_row G w (pos w)
  have est := degree_separated_covariance G hp pos expands (i+a) (j-(i+a)) (N-j)
    (fun zs ↦ F (traceWindow i a zs)) (fun zs ↦ J (zs.take (b+1)))
    (fun zs ↦ hF _) (fun zs ↦ hJ _)
  dsimp only at est
  rw [weighted_window bal row le_rfl F] at est
  have suff := weighted_prefix bal row b (N-j-b) J
  rw [show b+(N-j-b) = N-j by omega] at suff
  simp only [traceWindow_prefix,show i+a+(j-(i+a)+(N-j)) = N by omega,
    show i+a+(j-(i+a)) = j by omega,suff] at est
  exact est

omit [DecidableEq V] in
theorem weightedTraceMean_mono {π : V → ℝ} {K : Matrix V V ℝ}
    (nnπ : ∀ u, 0 ≤ π u) (nnK : ∀ u v, 0 ≤ K u v)
    (N : ℕ) {F J : List V → ℝ} (le : ∀ zs, F zs ≤ J zs) :
    weightedTraceMean π K N F ≤ weightedTraceMean π K N J := by
  exact sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
    (walkMean_mono K nnK fun zs _ ↦ le zs) (nnπ u)

omit [DecidableEq V] in
theorem weightedTraceMean_const {π : V → ℝ} {K : Matrix V V ℝ}
    (mass : ∑ u, π u = 1) (row : ∀ u, ∑ v,K u v = 1) (N : ℕ) (c : ℝ) :
    weightedTraceMean π K N (fun _ ↦ c) = c := by
  rw [weightedTraceMean]
  simp only [walkMean_const K row,← sum_mul,mass,one_mul]

omit [DecidableEq V] in
theorem weightedTraceMean_scale (π : V → ℝ) (K : Matrix V V ℝ)
    (N : ℕ) (c : ℝ) (F : List V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ c * F zs) = c * weightedTraceMean π K N F := by
  unfold weightedTraceMean
  simp only [walkMean_scale,mul_left_comm (π _) c,mul_sum]

omit [DecidableEq V] in
private theorem weightedTraceMean_add (π : V → ℝ) (K : Matrix V V ℝ)
    (N : ℕ) (F J : List V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ F zs + J zs) =
      weightedTraceMean π K N F + weightedTraceMean π K N J := by
  simp only [weightedTraceMean,walkMean_add,mul_add,sum_add_distrib]

omit [DecidableEq V] in
private theorem weightedTraceMean_sub (π : V → ℝ) (K : Matrix V V ℝ)
    (N : ℕ) (F J : List V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ F zs - J zs) =
      weightedTraceMean π K N F - weightedTraceMean π K N J := by
  rw [show (fun zs ↦ F zs - J zs) = (fun zs ↦ F zs + (-1)*J zs) by
    funext zs
    ring,weightedTraceMean_add,weightedTraceMean_scale]
  ring

omit [DecidableEq V] in
private theorem weightedTraceMean_center {π : V → ℝ} {K : Matrix V V ℝ}
    (mass : ∑ u, π u = 1) (row : ∀ u, ∑ v,K u v = 1)
    (N : ℕ) (F J : List V → ℝ) (μ : ℝ)
    (hf : weightedTraceMean π K N F = μ) (hj : weightedTraceMean π K N J = μ) :
    weightedTraceMean π K N (fun zs ↦ (F zs-μ)*(J zs-μ)) =
      weightedTraceMean π K N (fun zs ↦ F zs * J zs) - μ^2 := by
  simp only [sub_mul,mul_sub,mul_comm (F _) μ, weightedTraceMean_sub,
    weightedTraceMean_scale,weightedTraceMean_const mass row,hf,hj]
  ring

theorem degree_window_variance [Nonempty V] {h : ℝ}
    (hp : 0 < h) (pos : ∀ u, 0 < G.degree u)
    (expands : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (N w : ℕ) (I : Finset ℕ) (room : ∀ i ∈ I,i+w ≤ N)
    (F : List V → ℝ) (bound : ∀ zs,F zs ∈ Set.Icc 0 1) :
    let μ := weightedTraceMean (degreeMass G) (halfLazy G) w F
    weightedTraceMean (degreeMass G) (halfLazy G) N
      (fun zs ↦ ((∑ i ∈ I,F (traceWindow i w zs)) - I.card*μ)^2)
        ≤ 2*I.card*(w + 1/(1-Real.sqrt (degreeRate h))) := by
  let π := degreeMass G
  let K := halfLazy G
  let μ := weightedTraceMean π K w F
  let X (i : ℕ) (zs : List V) := F (traceWindow i w zs)
  let C (i j : ℕ) := weightedTraceMean π K N (fun zs ↦ X i zs * X j zs) - μ^2
  have ν : 0 < volume G := sum_pos (fun u _ ↦ by exact_mod_cast pos u) univ_nonempty
  have nn (u : V) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) ν.le
  have mass := degreeMass_sum G ν
  have row := fun u ↦ halfLazy_row G u (pos u)
  have unit (t : ℕ) {J : List V → ℝ} (b : ∀ zs, J zs ∈ Set.Icc 0 1) :
      weightedTraceMean π K t J ∈ Set.Icc 0 1 := by
    constructor
    · rw [← weightedTraceMean_const mass row t 0]
      exact weightedTraceMean_mono nn (halfLazy_nonneg G) t (fun zs ↦ (b zs).1)
    · rw [← weightedTraceMean_const mass row t 1]
      exact weightedTraceMean_mono nn (halfLazy_nonneg G) t (fun zs ↦ (b zs).2)
  have mu : μ ∈ Set.Icc 0 1 := unit w bound
  have mean (i) (hi : i ∈ I) : weightedTraceMean π K N (X i) = μ :=
    weighted_window (halfLazy_balanced G pos) row (room _ hi) F
  have near (i j) : |C i j| ≤ 1 := by
    have both := unit N (J := fun zs ↦ X i zs * X j zs)
      (fun zs ↦ ⟨mul_nonneg (bound _).1 (bound _).1,mul_le_one₀ (bound _).2 (bound _).1 (bound _).2⟩)
    dsimp only [C]
    apply abs_le.mpr
    constructor <;> nlinarith [both.1,both.2,mu.1,mu.2,mul_nonneg mu.1 (sub_nonneg.mpr mu.2),sq_nonneg μ]
  have symm (i j) : |C i j| = |C j i| := by simp [C,mul_comm]
  have far (i) (_ : i ∈ I) (j) (hj : j ∈ I) (gap : i+w ≤ j) :
      |C i j| ≤ (Real.sqrt (degreeRate h)) ^ (j-(i+w)) := by
    simpa only [C,X,μ,K,π,pow_two] using degree_traceWindow_covariance G hp pos expands gap
      (room j hj) F F bound bound
  have rate : Real.sqrt (degreeRate h) < 1 := by
    have bounds := degreeRate_bounds hp
    nlinarith [Real.sq_sqrt bounds.1.le,Real.sqrt_nonneg (degreeRate h)]
  have total := covariance_double_sum I w (Real.sqrt_nonneg _) rate (fun i j ↦ |C i j|)
    symm (fun _ _ ↦ abs_nonneg _) (fun i _ j _ ↦ near i j) far
  have expand (zs : List V) : ((∑ i ∈ I,X i zs) - I.card*μ)^2 =
      ∑ i ∈ I,∑ j ∈ I,(X i zs-μ)*(X j zs-μ) := by
    rw [← sum_mul_sum,pow_two,sum_sub_distrib]
    simp
  change weightedTraceMean π K N (fun zs ↦ ((∑ i ∈ I,X i zs)-I.card*μ)^2) ≤ _
  simp_rw [expand,weightedTraceMean_sum]
  exact (sum_le_sum (fun i hi ↦ sum_le_sum (fun j hj ↦
    (weightedTraceMean_center mass row N (X i) (X j) μ (mean i hi) (mean j hj)).le.trans
      (le_abs_self _)))).trans total

theorem degree_window_shortfall [Nonempty V] {h : ℝ}
    (hp : 0 < h) (pos : ∀ u, 0 < G.degree u)
    (expands : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (N w : ℕ) (I : Finset ℕ) (room : ∀ i ∈ I,i+w ≤ N) (ne : I.Nonempty)
    (F : List V → ℝ) (bound : ∀ zs,F zs ∈ Set.Icc 0 1)
    {ε : ℝ} (ep : 0 < ε) (lower : ε ≤ weightedTraceMean (degreeMass G) (halfLazy G) w F) :
    weightedTraceMean (degreeMass G) (halfLazy G) N (fun zs ↦ eventIndicator
      ((∑ i ∈ I,F (traceWindow i w zs)) < ε * I.card / 2)) ≤
        (8*(w + 1/(1-Real.sqrt (degreeRate h)))) / (ε^2 * I.card) := by
  let K := halfLazy G
  let π := degreeMass G
  let μ := weightedTraceMean π K w F
  let m : ℝ := I.card
  have mp : 0 < m := by dsimp [m]; exact_mod_cast card_pos.mpr ne
  let X (zs : List V) := ∑ i ∈ I,F (traceWindow i w zs)
  have vp : 0 < volume G := sum_pos (fun u _ ↦ by exact_mod_cast pos u) univ_nonempty
  have nonneg (u : V) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) vp.le
  have point (zs : List V) : (ε*m/2)^2 * eventIndicator (X zs < ε*m/2) ≤ (X zs - m*μ)^2 := by
    by_cases bad : X zs < ε*m/2
    · simp only [eventIndicator,if_pos bad,mul_one]
      have le : ε*m/2 ≤ m*μ-X zs := by nlinarith [mul_le_mul_of_nonneg_left lower mp.le]
      nlinarith [pow_le_pow_left₀ (by positivity) le 2]
    · simp [eventIndicator,bad,sq_nonneg]
  have loss := weightedTraceMean_mono nonneg (halfLazy_nonneg G) N point
  rw [weightedTraceMean_scale] at loss
  have var := degree_window_variance G hp pos expands N w I room F bound
  have est := loss.trans var
  change _ * weightedTraceMean π K N _ ≤ 2*m*_ at est
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos ep) mp)).mpr
  have hh := mul_le_mul_of_nonneg_right est (by positivity : (0:ℝ) ≤ 4/m)
  change (weightedTraceMean π K N (fun zs ↦ eventIndicator (X zs < ε*m/2))) * (ε^2 * m) ≤ _
  convert hh using 1 <;> field_simp [mp.ne'] <;> ring_nf

theorem exists_degree_concentrated_arc_windows {α A η h : ℝ} {m : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B D : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, ∀ N (I : Finset ℕ), I.Nonempty → (∀ j ∈ I,j+(k+(B+k)) ≤ N) →
        let w := k+(B+k)
        weightedTraceMean (degreeMass (H (f i))) (halfLazy (H (f i))) N (fun zs ↦ eventIndicator
          ((∑ j ∈ I,eventIndicator (HalfArcAtTime (H (f i)) B D s k k (traceWindow j w zs))) <
            ε*I.card/2)) ≤ (8*((w:ℝ) + 1/(1-Real.sqrt (degreeRate h)))) / (ε^2 * I.card) := by
  obtain ⟨f,S,B,D,ε,mono,ne,gcd,sp,ep,all⟩ :=
    exists_degree_linear_expected_occurrences ha hl he hp H mind mom dense orders conn deleted expand
  refine ⟨f,S,B,D,ε,mono,ne,gcd,sp,ep,fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro s hs N I ine room
  let w := k+(B+k)
  let F (zs : List (Fin (n (f i)))) := eventIndicator (HalfArcAtTime (H (f i)) B D s k k zs)
  have bound (zs) : F zs ∈ Set.Icc 0 1 := by
    unfold F eventIndicator
    split <;> constructor <;> norm_num
  have inTime (j : ℕ) (hj : j ∈ ({k} : Finset ℕ)) : k ≤ j ∧ j+B+k ≤ w := by
    have eq := mem_singleton.mp hj
    subst j
    dsimp [w]
    omega
  have lower := hi s hs w {k} inTime
  have score : halfArcOccurrenceCount (H (f i)) B D s k {k} = F := by
    funext zs
    simp [halfArcOccurrenceCount,F]
  simp only [card_singleton,Nat.cast_one,mul_one,score] at lower
  exact @degree_window_shortfall (Fin (n (f i))) _ (instDecidableEqFin _) (H (f i)) _ _
    h hp (fun u ↦ (Nat.zero_lt_succ 2).trans_le (mind (f i) u)) (expand (f i)) N w I room ine F bound
    ε ep lower

end Erdos64.ExpanderDegreeMoments
