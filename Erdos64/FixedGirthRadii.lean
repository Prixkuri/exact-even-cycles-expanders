import Erdos64.FixedGirthBudgets

namespace Erdos64.FixedOrdinaryGirth

/-- Choose the two growth radii from the short-cycle cutoff and the
reservoir growth exponent. The loss around each previously used vertex
has an exponent at most a fixed multiple of the fourth power of l. -/
theorem component_radius_bounds (b A : ℕ) :
    ∃ C : ℕ, ∀ l cutoff j : ℕ, 1 ≤ l → cutoff ≤ A*l → j ≤ 44*l →
    let P := exitDepth b cutoff
    let gap := 1000*b*j*(j+2)
    let R := P+gap
    let m := cutoff+1+4*R*(b+1)
    let M := P+1000*b*m*(m+2)
    let cost := 2*M+cutoff+2
    let radius := gap+(M+cutoff+2*R)
    (cutoff+1)*(b+1)^(4*R) < 2^m ∧
    gap ≤ C*l^2 ∧ R ≤ C*l^2 ∧ m ≤ C*l^2 ∧
    Nat.clog 2 ((cutoff+2)^3) ≤ C*l^2 ∧
    cost ≤ C*l^4 ∧ radius+2*(Nat.log 2 cutoff+1)*(2*P) ≤ C*l^4 := by
  let a := A+2
  let p₀ := (500*b+1)^2 + 1000*b*(3*a)*(3*a+2) + 1
  let g₀ := 1000*b*44*46
  let r₀ := p₀+g₀
  let m₀ := a+4*r₀*(b+1)
  let M₀ := p₀+1000*b*m₀*(m₀+2)
  let c₀ := 2*M₀+a
  let z₀ := g₀+M₀+a+2*r₀+4*a*p₀
  refine ⟨g₀+r₀+m₀+3*a+c₀+z₀,?_⟩
  intro l cutoff j hl cut js P gap R m M cost radius
  have l2 : l ≤ l^2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < l) (by decide : 1 ≤ 2)
  have l4 : l^2 ≤ l^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have cut2 : cutoff+2 ≤ a*l := by dsimp [a]; nlinarith
  have logBound : Nat.clog 2 ((cutoff+2)^3) ≤ 3*(a*l) := by
    apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    rw [Nat.mul_comm 3, Nat.pow_mul]
    exact Nat.pow_le_pow_left (cut2.trans Nat.lt_two_pow_self.le) 3
  have scaled (x : ℕ) : x ≤ x*l := by simpa using Nat.mul_le_mul_left x hl
  have quad (x : ℕ) : x*l ≤ x*l^2 := Nat.mul_le_mul_left _ l2
  have fourth (x : ℕ) : x*l^2 ≤ x*l^4 := Nat.mul_le_mul_left _ l4
  have pBound : P ≤ p₀*l^2 := by
    let q := Nat.clog 2 ((cutoff+2)^3)
    change (500*b+1)^2+1000*b*q*(q+2)+1 ≤ _
    have q1 : q ≤ (3*a)*l := by dsimp [q]; linarith only [logBound,mul_assoc 3 a l]
    have q2 : q+2 ≤ (3*a+2)*l := by nlinarith
    calc
      _ ≤ (500*b+1)^2*l^2+1000*b*((3*a)*l)*((3*a+2)*l)+l^2 := by
        gcongr <;> first | exact (scaled _).trans (quad _) | omega
      _ = _ := by dsimp [p₀]; ring
  have gBound : gap ≤ g₀*l^2 := by
    dsimp [gap]
    calc
      _ ≤ 1000*b*(44*l)*(46*l) := by gcongr; omega
      _ = _ := by dsimp [g₀]; ring
  have rBound : R ≤ r₀*l^2 := by dsimp [R,r₀]; rw [Nat.add_mul]; omega
  have mBound : m ≤ m₀*l^2 := by
    calc
      _ ≤ a*l^2+4*(r₀*l^2)*(b+1) := Nat.add_le_add (by have := cut2.trans (quad a); omega)
        (by gcongr)
      _ = _ := by dsimp [m₀]; ring
  have Mbound : M ≤ M₀*l^4 := by
    have add : m+2 ≤ (m₀+2)*l^2 := by rw [Nat.add_mul]; omega
    calc
      _ ≤ p₀*l^4+1000*b*(m₀*l^2)*((m₀+2)*l^2) :=
        Nat.add_le_add (pBound.trans (fourth _)) (by gcongr)
      _ = _ := by dsimp [M₀]; ring
  have cBound : cost ≤ c₀*l^4 := by
    have bound := (cut2.trans (quad _)).trans (fourth _)
    dsimp [cost,c₀]; rw [Nat.add_mul,Nat.mul_assoc]; omega
  have zBound : radius+2*(Nat.log 2 cutoff+1)*(2*P) ≤ z₀*l^4 := by
    have log : Nat.log 2 cutoff+1 ≤ a*l^2 := by
      have := Nat.log_le_self 2 cutoff
      have := cut2.trans (quad _)
      omega
    dsimp [radius]
    calc
      _ ≤ g₀*l^4+(M₀*l^4+a*l^4+2*(r₀*l^4))+2*(a*l^2)*(2*(p₀*l^2)) := by
        gcongr <;> first | exact gBound.trans (fourth _) | exact rBound.trans (fourth _)
                         | exact (le_trans (by omega : cutoff ≤ a*l) (quad _)).trans (fourth _)
      _ = _ := by dsimp [z₀]; ring
  have room : (cutoff+1)*(b+1)^(4*R) < 2^m := by
    dsimp [m]
    rw [Nat.pow_add,Nat.mul_comm (4*R),Nat.pow_mul 2 (b+1) (4*R)]
    exact Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (by positivity)
  refine ⟨room,gBound.trans ?_,rBound.trans ?_,mBound.trans ?_,logBound.trans ?_,
    cBound.trans ?_,zBound.trans ?_⟩
  all_goals first | apply Nat.mul_le_mul_right; omega
                  | rw [← Nat.mul_assoc]; apply (quad _).trans; apply Nat.mul_le_mul_right; omega

/-- Absorb the fourth power of the rounded logarithmic radius scale into s. -/
theorem eventual_rounded_log_fourth : ∃ s₀ : ℝ, ∀ s ≥ s₀,
    (⌈1+Real.logb 2 s⌉₊ : ℝ)^4 ≤ s := by
  let c := (Real.log 2)^4/81
  have log2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have cp : 0 < c := by dsimp [c]; positivity
  obtain ⟨s₀,bound⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ) < 1)).bound cp)
  refine ⟨max s₀ 2,?_⟩
  intro s hs
  have big := (le_max_right s₀ 2).trans hs
  have sp : 0 < s := by linarith
  have logOne : 1 ≤ Real.logb 2 s := by
    simpa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using
      Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2) big
  have small := bound s ((le_max_left ..).trans hs)
  have small' : (Real.log s)^4 ≤ c*s := by
    simpa [Real.norm_eq_abs,abs_of_pos sp,abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ s))] using small
  have rounded := Nat.ceil_lt_add_one (by linarith : 0 ≤ 1+Real.logb 2 s)
  calc
    _ ≤ (3*Real.logb 2 s)^4 := by gcongr; linarith
    _ = 81*(Real.log s)^4/(Real.log 2)^4 := by rw [Real.logb]; ring
    _ ≤ s := by apply (div_le_iff₀ (by positivity)).mpr; dsimp [c] at small'; linarith

/-- Compute one cubic bound for every cost fed into the global budget
lemma, using the actual rounded step count in the connector. -/
theorem cubic_network_costs (b A : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ cutoff : ℕ,
    let l := ⌈1+Real.logb 2 s⌉₊
    let j := ⌈44*Real.logb 2 s⌉₊
    let h := ⌈s⌉₊
    let P := exitDepth b cutoff
    let gap := 1000*b*j*(j+2)
    let R := P+gap
    let m := cutoff+1+4*R*(b+1)
    let cost := 2*(P+1000*b*m*(m+2))+cutoff+2
    let L := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+2*R
    let bridge := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+4*R
    cutoff ≤ A*l →
    (cost:ℝ) ≤ C*s^3 ∧ ((2*bridge+cost : ℕ):ℝ) ≤ C*s^3 ∧
      ((bridge+cost : ℕ):ℝ) ≤ C*s^3 ∧ (L:ℝ) ≤ C*s^3 ∧ (gap:ℝ) ≤ C*s^3 := by
  obtain ⟨B,radii⟩ := component_radius_bounds b A
  obtain ⟨s₀,logBound⟩ := eventual_rounded_log_fourth
  let C : ℝ := 13*B+8*(200*b+1)+1
  refine ⟨C,by dsimp [C]; linarith [show (0:ℝ) ≤ B by positivity,show (0:ℝ) ≤ b by positivity], max s₀ 2,?_⟩
  intro s hs cutoff l j h P gap R m cost L bridge cut
  have s2 := (le_max_right s₀ 2).trans hs
  have sp : 0 < s := by linarith
  have logpos := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith : 1 ≤ s)
  have low : 1+Real.logb 2 s ≤ (l:ℝ) := Nat.le_ceil _
  have ln : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ l)
  have js : j ≤ 44*l := Nat.ceil_le.mpr (by push_cast; linarith)
  obtain ⟨_,g,r,_,_,c,_⟩ := radii l cutoff j ln cut js
  have l4 : (l:ℝ)^4 ≤ s := logBound s ((le_max_left ..).trans hs)
  have l2 : (l:ℝ)^2 ≤ (l:ℝ)^4 := pow_le_pow_right₀ (by exact_mod_cast ln) (by decide)
  have s3 : s ≤ s^3 := by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ s) (by decide : 1 ≤ 3)
  have bound2 {x : ℕ} (hx : x ≤ B*l^2) : (x:ℝ) ≤ B*s^3 :=
    le_trans (by exact_mod_cast hx : (x:ℝ) ≤ B*(l:ℝ)^2)
      (mul_le_mul_of_nonneg_left ((l2.trans l4).trans s3) (by positivity))
  have gc := bound2 g
  have rc := bound2 r
  have cc : (cost:ℝ) ≤ B*s^3 := le_trans (by exact_mod_cast c : (cost:ℝ) ≤ B*(l:ℝ)^4)
    (mul_le_mul_of_nonneg_left (l4.trans s3) (by positivity))
  have hh : (h:ℝ) ≤ 2*s := by have := Nat.ceil_lt_add_one sp.le; dsimp [h]; linarith
  have step := Nat.ceil_lt_add_one (show 0 ≤ 200*(b:ℝ)*s^2 by positivity)
  have prod := mul_le_mul hh (show (⌈200*(b:ℝ)*s^2⌉₊:ℝ) ≤ (200*b+1)*s^2 by
    nlinarith [sq_nonneg (s-1)]) (Nat.cast_nonneg _) (by positivity)
  change (gap:ℝ) ≤ _ at gc
  change (R:ℝ) ≤ _ at rc
  dsimp only [bridge,L,C]
  push_cast
  constructor <;> repeat' apply And.intro
  all_goals nlinarith only [gc,rc,cc,prod,show 0 ≤ (B:ℝ)*s^3 by positivity,
    show 0 ≤ (b:ℝ)*s^3 by positivity,show 0 ≤ s^3 by positivity]

end Erdos64.FixedOrdinaryGirth
