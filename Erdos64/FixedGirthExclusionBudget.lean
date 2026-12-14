import Erdos64.FixedGirthRadii

namespace Erdos64.FixedOrdinaryGirth

/-- The fourth-power radius bound and a polynomial number of starting
vertices fit the paper's exp((log₂ s)^8) budget with coefficient one. -/
theorem eventual_exclusion_product (b d : ℕ) (K C : ℝ) (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ w r : ℕ, (w:ℝ) ≤ K*s^d →
    (r:ℝ) ≤ C*(⌈1+Real.logb 2 s⌉₊:ℝ)^4 →
    w*(b+1)^r ≤ ⌊Real.exp ((Real.logb 2 s)^8)⌋₊ := by
  let T := Real.log K + d*Real.log 2 + 81*C*Real.log ((b:ℝ)+1) + 1
  refine ⟨(2:ℝ)^(max 1 T),?_⟩
  intro s hs w r hw hr
  let v := Real.logb 2 s
  have sp : 0 < s := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hs
  have grow : max 1 T ≤ v := by
    exact (Real.le_logb_iff_rpow_le (by norm_num) sp).mpr hs
  have v1 := (le_max_left ..).trans grow
  have Tv := (le_max_right ..).trans grow
  have v4 : v ≤ v^4 := by simpa using pow_le_pow_right₀ v1 (by decide : 1 ≤ 4)
  have o4 : 1 ≤ v^4 := v1.trans v4
  have tick := Nat.ceil_lt_add_one (show 0 ≤ 1+v by linarith)
  have rounded : (⌈1+v⌉₊:ℝ)^4 ≤ (3*v)^4 := by gcongr; linarith
  have r4 : (r:ℝ) ≤ (81*C)*v^4 := by
    calc
      _ ≤ C*(⌈1+v⌉₊:ℝ)^4 := hr
      _ ≤ C*(3*v)^4 := mul_le_mul_of_nonneg_left rounded hC
      _ = _ := by ring
  have logs : Real.log s = Real.log 2*v := by dsimp [v,Real.logb]; field_simp
  have bpos : 0 ≤ Real.log ((b:ℝ)+1) := Real.log_nonneg (by linarith [show (0:ℝ) ≤ b by positivity])
  have dpos : 0 ≤ d*Real.log 2 := by positivity
  have exponent : Real.log K + d*Real.log s + r*Real.log ((b:ℝ)+1) ≤ v^8 := by
    calc
      _ ≤ T*v^4 := by
        rw [logs]; dsimp [T]
        nlinarith only [mul_le_mul_of_nonneg_left o4 (Real.log_nonneg hK),
          mul_le_mul_of_nonneg_left v4 dpos,mul_le_mul_of_nonneg_right r4 bpos,o4]
      _ ≤ v^4*v^4 := mul_le_mul_of_nonneg_right (Tv.trans v4) (by positivity)
      _ = _ := by ring
  have bound := Real.exp_le_exp.mpr exponent
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by linarith : 0<K),
    Real.exp_log sp,Real.exp_log (by positivity : 0 < (b:ℝ)+1)] at bound
  apply Nat.le_floor
  push_cast
  exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans bound

/-- The same integer deletion budget covers all protected neighborhoods
and the largest local expansion test. -/
theorem eventual_network_exclusion (b C : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ available radius exponent : ℕ,
    let l := ⌈1+Real.logb 2 s⌉₊
    (available:ℝ) ≤ K*s^40 → radius ≤ C*l^4 → exponent ≤ C*l^4 →
    let deletion := ⌊Real.exp ((Real.logb 2 s)^8)⌋₊
    available*(b+1)^radius ≤ deletion ∧ 2^exponent ≤ deletion := by
  obtain ⟨s₁,neighborhood⟩ := eventual_exclusion_product b 40 K C hK (Nat.cast_nonneg _)
  obtain ⟨s₂,localSize⟩ := eventual_exclusion_product 1 0 1 C le_rfl (Nat.cast_nonneg _)
  refine ⟨max s₁ s₂,?_⟩
  intro s hs available radius exponent l hw hr he deletion
  exact ⟨neighborhood s ((le_max_left ..).trans hs) _ _ hw (by exact_mod_cast hr),
    by simpa using localSize s ((le_max_right ..).trans hs) 1 exponent (by simp) (by exact_mod_cast he)⟩

/-- The quantitative network hypotheses hold simultaneously at large
order. The remaining assumptions concern only the input graph: expansion,
short cycles after deletion, degree bounds and marked vertices on cycles. -/
theorem fixed_girth_expander_power_cycle (b A : ℕ) (hb : 0 < b) :
    ∃ g n₀ : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], g ≤ G.girth → n₀ ≤ Fintype.card V →
    let H := (Finset.univ : Finset V)
    let s := scale (Fintype.card V)
    let limit := Real.exp ((Real.logb 2 s)^8)
    (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
    (∀ S : Finset V, S.Nonempty → S.card ≤ ⌈limit⌉₊ →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S : Finset V, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/s^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ X : Finset V, X.card ≤ ⌊limit⌋₊ → ∃ t ≤ A*⌈1+Real.logb 2 s⌉₊,
      HasCycleLength (G.induce ((H \ X : Finset V) : Set V)) t) →
    (∀ {u : V} (p : G.Walk u u) [NeZero p.length], p.IsCycle → 6 ≤ p.length →
      ∃ B : Finset (ZMod p.length), (∀ x ∈ B, 3 ≤ G.degree (p.getVert x.val)) ∧
        49*p.length ≤ 100*B.card ∧ ∀ x : ZMod p.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
    HasPowerCycle G := by
  classical
  obtain ⟨g,build⟩ := power_cycle_of_robust_short_cycles b hb
  obtain ⟨C,hC,s₁,costs⟩ := cubic_network_costs b A
  obtain ⟨K,hK,s₂,budgets⟩ := eventual_network_budgets b C hC
  obtain ⟨B,radii⟩ := component_radius_bounds b A
  obtain ⟨s₃,exclusion⟩ := eventual_network_exclusion b (B+44) (K+4) (by linarith)
  let coeff : ℝ := 2*(1000*(b:ℝ)*45*47)
  obtain ⟨n₁,centerRoom⟩ := eventual_center_room b centerCount 40 coeff (by
    dsimp [coeff]; exact mul_pos (by norm_num) (by positivity))
  have growth : Filter.Tendsto (fun n : ℕ => scale n) Filter.atTop Filter.atTop := by
    apply (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  obtain ⟨n₂,above⟩ := Filter.eventually_atTop.1
    (growth.eventually_ge_atTop (max (max s₁ s₂) (max s₃ 2)))
  refine ⟨g,max n₁ n₂,?_⟩
  intro V _ _ _ G _ girth order H s limit deg localExp globalExp short marks
  have big := above _ ((le_max_right ..).trans order)
  change max (max s₁ s₂) (max s₃ 2) ≤ s at big
  have h₁₂ := (le_max_left ..).trans big
  have h₃₂ := (le_max_right ..).trans big
  have hs : 2 ≤ s := (le_max_right ..).trans h₃₂
  let l := ⌈1+Real.logb 2 s⌉₊
  let cutoff := A*l
  let j := ⌈44*Real.logb 2 s⌉₊
  let h := ⌈s⌉₊
  let k := ⌈s^40⌉₊
  let P := exitDepth b cutoff
  let gap := 1000*b*j*(j+2)
  let R := P+gap
  let m := cutoff+1+4*R*(b+1)
  let M := P+1000*b*m*(m+2)
  let cost := 2*M+cutoff+2
  let L := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+2*R
  let bridge := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+4*R
  let stride := 2*bridge+cost
  let charge := bridge+cost
  have ln : 1 ≤ l := by
    have logpos := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1 ≤ s)
    have low : 1+Real.logb 2 s ≤ (l:ℝ) := Nat.le_ceil _
    exact_mod_cast (by linarith : (1:ℝ) ≤ l)
  have js : j ≤ 44*l := Nat.ceil_le.mpr (by
    push_cast
    linarith [Nat.le_ceil (1+Real.logb 2 s)])
  obtain ⟨fit,exp44,_,depth,_,gapBound⟩ := network_growth_indices b _ Fintype.card_pos hs
  obtain ⟨pass,_,_,ml,cl,_,radius⟩ := radii l cutoff j ln le_rfl js
  obtain ⟨cc,st,ch,lc,gc⟩ := costs s ((le_max_left ..).trans h₁₂) cutoff le_rfl
  obtain ⟨t,e,hk,power,scaleBig,costBound⟩ := budgets s ((le_max_right ..).trans h₁₂)
  obtain ⟨smallBound,totalBound,room⟩ := costBound cost stride charge L gap cc st ch lc gc
  let small := Fintype.card CenterPair*(cost+t*charge)+2*cost+t*charge+Fintype.card TerminalIndex*(L+1)
  let full := centerCount*k+Fintype.card CenterPair*(2*k)+Fintype.card ReservoirIndex*k
  let available := small+full+2*k
  change ((small+full : ℕ):ℝ) ≤ K*s^40 at totalBound
  have o : 1 ≤ s^40 := one_le_pow₀ (by linarith)
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ s^40 by positivity)
  have avail : (available:ℝ) ≤ (K+4)*s^40 := by
    dsimp only [available]
    push_cast at totalBound ⊢
    dsimp only [k]
    linarith
  let q := max j (max (Nat.clog 2 ((cutoff+2)^3)) (max m j))
  have l2 : l^2 ≤ l^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have l1 : l ≤ l^4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < l) (by decide : 1 ≤ 4)
  have cap (x) (hx : x ≤ B*l^2) : x ≤ (B+44)*l^4 := hx.trans (Nat.mul_le_mul (by omega) l2)
  have jq : j ≤ (B+44)*l^4 := js.trans (Nat.mul_le_mul (by omega) l1)
  have qcap : q ≤ (B+44)*l^4 := max_le jq (max_le (cap _ cl) (max_le (cap _ ml) jq))
  obtain ⟨del,localRange⟩ := exclusion s ((le_max_left ..).trans h₃₂) available _ q avail
    (radius.trans (Nat.mul_le_mul_right _ (by omega : B ≤ B+44))) qcap
  have centerSpace := centerRoom _ ((le_max_left ..).trans order) 0 (gap+gap) (by
    simpa using (zero_le_one.trans o)) (by
    change ((gap+gap : ℕ):ℝ) ≤ coeff*(1+Real.logb 2 s)^2
    change (gap:ℝ) ≤ _ at gapBound
    push_cast; dsimp [coeff]; linarith)
  apply build G j h j m R k cutoff t e ⌊limit⌋₊ K girth hK (Nat.ceil_pos.mpr (by positivity))
    fit fit le_rfl pass del scaleBig (Nat.le_ceil _) exp44 (by simpa [H] using depth)
    smallBound totalBound (by simpa [H,k,s] using centerSpace) room hk power deg
  · intro S non bound
    exact localExp S non ((bound.le.trans localRange).trans (Nat.floor_le_ceil _))
  · exact fun S _ => globalExp S
  · exact short
  · exact marks

end Erdos64.FixedOrdinaryGirth
