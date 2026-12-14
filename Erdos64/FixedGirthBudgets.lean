import Erdos64.FixedGirthExpanderNetwork

namespace Erdos64.FixedOrdinaryGirth

/-- Use the first power of two at least s^9 as the target cycle length.
The chain threshold measures twice the midpoint of one of eight blocks. -/
theorem dyadic_network_threshold (s : ℝ) (hs : 2 ≤ s) :
    ∃ t e : ℕ, 2 ≤ e ∧ 4*t = 2^e ∧ s^9 ≤ 4*(t : ℝ) ∧ (t : ℝ) ≤ s^9 := by
  let n := ⌈s^9⌉₊
  let e := Nat.clog 2 n
  have big : (2 : ℝ)^9 ≤ s^9 := by gcongr
  have ceil : s^9 ≤ (n : ℝ) := Nat.le_ceil _
  have close : (n : ℝ) < s^9+1 := Nat.ceil_lt_add_one (by positivity)
  have nbig : 2 < n := by
    by_contra! h
    have : (n : ℝ) ≤ 2 := by exact_mod_cast h
    norm_num at big
    linarith
  have expMin : 2 ≤ e := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by simpa using nbig)
  have upper := Nat.pow_pred_clog_lt_self Nat.one_lt_two (by omega : 1 < n)
  change 2^(e-1) < n at upper
  have lower : n ≤ 2^e := Nat.le_pow_clog Nat.one_lt_two _
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le expMin
  have pow : 4*2^a = 2^e := by rw [ea,pow_add]; rfl
  have pred : e-1 = a+1 := by omega
  rw [pred,pow_succ] at upper
  refine ⟨2^a,e,expMin,pow,ceil.trans (by exact_mod_cast pow ▸ lower),?_⟩
  have u : (2:ℝ)^a*2 < n := by exact_mod_cast upper
  push_cast
  norm_num at big
  linarith

/-- Uniform budget estimates for all sufficiently large scales. The
constants may depend on b, the Ramsey count and the common cubic bound
on individual chain and lead costs. -/
theorem eventual_network_budgets (b : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀,
    ∃ threshold exponent : ℕ, 2 ≤ exponent ∧ 4*threshold = 2^exponent ∧
    2000*K*b ≤ s ∧ ∀ cost stride charge L gap : ℕ,
    (cost : ℝ) ≤ C*s^3 → (stride : ℝ) ≤ C*s^3 → (charge : ℝ) ≤ C*s^3 →
    (L : ℝ) ≤ C*s^3 → (gap : ℝ) ≤ C*s^3 →
    let k := ⌈s^40⌉₊
    let small := Fintype.card CenterPair*(cost+threshold*charge)+2*cost+threshold*charge+
      Fintype.card TerminalIndex*(L+1)
    let full := centerCount*k+Fintype.card CenterPair*(2*k)+Fintype.card ReservoirIndex*k
    (small : ℝ) ≤ K*s^12 ∧ ((small+full : ℕ) : ℝ) ≤ K*s^40 ∧
      cost+(stride+2*(2*L+2*gap)+8)*stride < threshold := by
  let a : ℝ := Fintype.card CenterPair
  let n : ℝ := Fintype.card TerminalIndex
  let f : ℝ := centerCount + 2*(Fintype.card CenterPair : ℝ) + Fintype.card ReservoirIndex
  let S := (2*a+3+2*n)*C
  let K := S+2*f+1
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨K,by dsimp [K]; linarith, max (2000*K*b) (100*C^2+2),?_⟩
  intro s hs
  have big := (le_max_right _ _).trans hs
  have s2 : 2 ≤ s := by nlinarith [sq_nonneg C]
  have s1 : 1 ≤ s := by linarith
  obtain ⟨t,e,emin,power,lo,hi⟩ := dyadic_network_threshold s s2
  refine ⟨t,e,emin,power,(le_max_left ..).trans hs,?_⟩
  intro cost stride charge L gap hc ht hq hL hg k small full
  have grow (i j : ℕ) (ij : i ≤ j) : s^i ≤ s^j := pow_le_pow_right₀ s1 ij
  have one : 1 ≤ s^3 := by simpa using grow 0 3 (by decide)
  have Cpos : 0 ≤ C := by linarith
  have unit : 1 ≤ C*s^3 := one.trans (le_mul_of_one_le_left (by positivity) hC)
  have c12 := mul_le_mul_of_nonneg_left (grow 3 12 (by decide)) Cpos
  have prod : (t : ℝ)*charge ≤ C*s^12 := calc
    _ ≤ s^9*(C*s^3) := mul_le_mul hi hq (by positivity) (by positivity)
    _ = _ := by ring
  have coreCost : (small : ℝ) ≤ S*s^12 := by
    dsimp [small]
    push_cast
    change a*(_+_) + _ + _ + n*(_+_) ≤ _
    calc
      _ ≤ a*(C*s^12+C*s^12)+2*(C*s^12)+C*s^12+n*(C*s^12+C*s^12) := by
        gcongr <;> first | exact hc.trans c12 | exact prod | exact hL.trans c12 | exact unit.trans c12
      _ = _ := by dsimp [S]; ring
  have kmax : (k : ℝ) ≤ 2*s^40 := by
    have close := Nat.ceil_lt_add_one (show 0 ≤ s^40 by positivity)
    have o := one.trans (grow 3 40 (by decide))
    dsimp [k]; linarith
  have storeCost : (full : ℝ) ≤ 2*f*s^40 := by
    dsimp [full]; push_cast
    calc
      _ = f*(k : ℝ) := by dsimp [f]; ring
      _ ≤ f*(2*s^40) := mul_le_mul_of_nonneg_left kmax hf
      _ = _ := by ring
  have sk : S ≤ K := by dsimp [K]; linarith
  refine ⟨coreCost.trans (mul_le_mul_of_nonneg_right sk (by positivity)),?_,?_⟩
  · push_cast
    have core := coreCost.trans (mul_le_mul_of_nonneg_left (grow 12 40 (by decide)) hS)
    dsimp [K]
    nlinarith only [core,storeCost,show 0 ≤ s^40 by positivity]
  · have left : (cost : ℝ)+((stride : ℝ)+2*(2*L+2*gap)+8)*stride ≤ 18*C^2*s^6 := by
      have factor : (stride : ℝ)+2*(2*L+2*gap)+8 ≤ 17*(C*s^3) := by linarith
      have p := mul_le_mul factor ht (by positivity) (by positivity)
      have u := mul_le_mul_of_nonneg_left unit (show 0 ≤ C*s^3 by positivity)
      nlinarith only [p,u,hc]
    have more : 72*C^2 < s^3 := by
      have := grow 1 3 (by decide)
      norm_num at this
      nlinarith [sq_nonneg C]
    have margin := mul_lt_mul_of_pos_right more (show 0 < s^6 by positivity)
    exact_mod_cast (show (cost : ℝ)+((stride : ℝ)+2*(2*L+2*gap)+8)*stride < t by
      nlinarith only [lo,left,margin])

/-- Rounded growth exponents for the global and local expansion phases.
The same local exponent reaches both the reservoir size and s^44. -/
theorem network_growth_indices (b n : ℕ) (pos : 0 < n) (large : 2 ≤ scale n) :
    let s := scale n
    let j := ⌈44*Real.logb 2 s⌉₊
    let h := ⌈s⌉₊
    let gap := 1000*b*j*(j+2)
    ⌈s^40⌉₊ ≤ 2^j ∧ s^44 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*s^44 ∧ n < 2*2^h ∧
      (h:ℝ) ≤ 2*s ∧ (gap:ℝ) ≤ (1000*(b:ℝ)*45*47)*(1+Real.logb 2 s)^2 := by
  intro s j h gap
  have hs : 2 ≤ s := large
  have logpos : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) (by linarith)
  have jlow : 44*Real.logb 2 s ≤ (j:ℝ) := Nat.le_ceil _
  have jhigh : (j:ℝ) < 44*Real.logb 2 s+1 := Nat.ceil_lt_add_one (by positivity)
  have power : (2:ℝ)^(44*Real.logb 2 s) = s^44 := by
    rw [← show Real.logb 2 (s^44) = 44*Real.logb 2 s by rw [Real.logb_pow]; norm_num]
    exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have lower : s^44 ≤ (2:ℝ)^j := by
    rw [← power,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) jlow
  have upper : (2:ℝ)^j ≤ 2*s^44 := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) jhigh.le).trans_eq ?_
    rw [Real.rpow_add (by norm_num),power,Real.rpow_one,mul_comm]
  have base : s^40 ≤ s^44 := pow_le_pow_right₀ (by linarith) (by decide)
  have ksize : ⌈s^40⌉₊ ≤ 2^j := Nat.ceil_le.mpr (by exact_mod_cast base.trans lower)
  have reach : (2*(n:ℝ)) ≤ 2^(h:ℝ) := (Real.logb_le_iff_le_rpow (by norm_num)
    (by positivity)).mp (Nat.le_ceil s)
  rw [Real.rpow_natCast] at reach
  have depth : 2*n ≤ 2^h := by exact_mod_cast reach
  refine ⟨ksize,lower,upper,by omega,?_,?_⟩
  · have hh : (h:ℝ) < s+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  · dsimp [gap]; push_cast
    calc
      _ ≤ 1000*(b:ℝ)*(45*(1+Real.logb 2 s))*(47*(1+Real.logb 2 s)) := by
        gcongr <;> linarith
      _ = _ := by ring

end Erdos64.FixedOrdinaryGirth
