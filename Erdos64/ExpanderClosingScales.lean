import Erdos64.ExpanderTwoPeriods

namespace Erdos64.ExpanderExactCycles

open Filter Topology

noncomputable def closingMixTime (ρ : ℝ) (n : ℕ) :=
  ⌈Real.log (3*(n:ℝ))/(-Real.log ρ)⌉₊

theorem closingMixTime_mixes {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1) {n : ℕ} (np : 0 < n) :
    (n:ℝ)*ρ^(closingMixTime ρ n) ≤ 1/3 := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast np
  have dpos := neg_pos.mpr (Real.log_neg pos lt)
  have h := (div_le_iff₀ dpos).mp (Nat.le_ceil (Real.log (3*(n:ℝ))/(-Real.log ρ)))
  have logle : Real.log ((3*(n:ℝ))*ρ^(closingMixTime ρ n)) ≤ 0 := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    dsimp [closingMixTime]
    linarith
  have product := Real.exp_le_exp.mpr logle
  rw [Real.exp_log (by positivity),Real.exp_zero] at product
  linarith

/-- The diagonal lower bound dominates every fixed multiple of the mixing
time, with room also for any fixed truncation and packing constants. -/
theorem missing_length_dominates_mix {ρ : ℝ} (rp : 0 < ρ) (rl : ρ < 1)
    {n P : ℕ → ℕ} (orders : Tendsto n atTop atTop)
    (low : ∀ j : ℕ, ((j:ℝ)+1)*Real.log (n j) ≤ P j) (a b : ℕ) :
    ∀ᶠ j in atTop, a*closingMixTime ρ (n j)+b ≤ P j := by
  have dpos := neg_pos.mpr (Real.log_neg rp rl)
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp orders)
  let C := 2/(-Real.log ρ)+1
  have large : ∀ᶠ j : ℕ in atTop,(a:ℝ)*C+b ≤ j := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [large, logs.eventually_ge_atTop 1,orders.eventually_ge_atTop 3] with j hj hlog h3
  change 1 ≤ Real.log (n j) at hlog
  have np : (0:ℝ) < n j := by exact_mod_cast (show 0 < n j by omega)
  have log3 := Real.log_le_log (by norm_num : 0 < (3:ℝ)) (show (3:ℝ) ≤ n j by exact_mod_cast h3)
  have ln : Real.log (3*(n j:ℝ)) ≤ 2*Real.log (n j) := by
    rw [Real.log_mul (by norm_num) np.ne']; linarith
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ Real.log (3*(n j:ℝ))/(-Real.log ρ) by
    apply div_nonneg _ dpos.le; apply Real.log_nonneg; linarith [show (3:ℝ) ≤ n j by exact_mod_cast h3])
  have scale : (closingMixTime ρ (n j) : ℝ) ≤ C*Real.log (n j) := by
    calc
      _ ≤ Real.log (3*(n j:ℝ))/(-Real.log ρ)+1 := ceil.le
      _ ≤ (2*Real.log (n j))/(-Real.log ρ)+Real.log (n j) :=
        add_le_add (div_le_div_of_nonneg_right ln dpos.le) hlog
      _ = _ := by dsimp [C]; ring
  have h := mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg a)
  have h' := mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ Real.log (n j))
  have hb := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg b)
  exact_mod_cast (show (a:ℝ)*closingMixTime ρ (n j)+b ≤ P j by nlinarith only [h,h',hb,low j,hlog])

/-- Any fixed integer multiplier of the missing length supplies a horizon
with the required birthday-collision estimate, also after subselection. -/
theorem missing_length_horizon_small {n P : ℕ → ℕ} (np : ∀ j,0 < n j)
    (pp : ∀ᶠ j in atTop,0 < P j)
    (high : ∀ j : ℕ,((j:ℝ)+1)*P j ≤ Real.sqrt (n j)) (A : ℕ) :
    Tendsto (fun j ↦ ((A*P j+1 : ℕ) : ℝ)^2/n j) atTop (𝓝 0) := by
  have limit := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (((A:ℝ)+1)^2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · filter_upwards with j; positivity
  filter_upwards [pp] with j hj
  have hi := high j
  have pn : 1 ≤ (P j:ℝ) := by exact_mod_cast hj
  have npos : 0 < (n j:ℝ) := by exact_mod_cast np j
  have sq := pow_le_pow_left₀ (by positivity) hi 2
  rw [Real.sq_sqrt npos.le] at sq
  have dom : (A:ℝ)*P j+1 ≤ ((A:ℝ)+1)*P j := by linarith
  have dsq := pow_le_pow_left₀ (by positivity) dom 2
  change _ ≤ ((A:ℝ)+1)^2*(1/((j:ℝ)+1))^2
  push_cast
  rw [div_pow,one_pow,mul_one_div]
  apply (div_le_div_iff₀ npos (by positivity)).2
  calc
    _ ≤ (((A:ℝ)+1)*P j)^2*((j:ℝ)+1)^2 := mul_le_mul_of_nonneg_right dsq (by positivity)
    _ = ((A:ℝ)+1)^2*(((j:ℝ)+1)*P j)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

/-- The early period can supply any fixed multiple of L copies, whereas
the late period supplies a fixed multiple of P chosen through A. -/
theorem two_period_geometry_of_dominance {p L A B k r copies : ℕ} (apos : 0 < A)
    (dominates : (100+10*copies)*L + (100+10*(r+B+k+copies)) ≤ p) :
    let N := 8*A*p
    let T := p/10
    let m := p/2-7*L
    let I := earlyStarts T L B k
    let J := lateStarts N k
    r+copies*(L+1) ≤ I.card ∧ r+A*p ≤ J.card ∧ T+2*L < m ∧
    (∀ t ∈ I,2*L < t+k ∧ t+k+B < T) ∧
    (∀ t ∈ J,N/2 ≤ t+k ∧ t+k+B ≤ N-L) ∧
    (∀ Q ∈ ({I,J} : Finset (Finset ℕ)),∀ t ∈ Q,t+(k+(B+k)) ≤ N) := by
  let q := A*p
  have pq : p ≤ q := by simpa [q] using Nat.mul_le_mul_right p apos
  have h := dominates
  rw [Nat.add_mul] at h
  let T := p/10
  have normalize : 8*A*p = 8*q := Nat.mul_assoc .. 
  dsimp only
  rw [normalize]
  change _ ≤ (earlyStarts T L B k).card ∧ _ ≤ (lateStarts (8*q) k).card ∧ T+2*L < p/2-7*L ∧ _
  have e : 2*L+1+(r+copies*(L+1))+(B+k+1) ≤ T := by
    dsimp [T]; rw [Nat.mul_add]; rw [Nat.mul_assoc] at h; omega
  have geom := two_period_geometry (r := r) (T := T) (L := L) (B := B) (k := k) (N := 8*q)
    (by omega) (by dsimp [T]; omega) (by omega) (by omega)
  refine ⟨?_,?_,?_,geom.2.2.1,?_,geom.2.2.2.2⟩
  · change r+copies*(L+1) ≤ (earlyStarts T L B k).card
    rw [earlyStarts,Nat.card_Icc]; omega
  · change r+q ≤ (lateStarts (8*q) k).card
    rw [lateStarts,Nat.card_Icc]; omega
  · dsimp [T]; omega
  · intro t ht
    obtain ⟨lo,hi⟩ := geom.2.2.2.1 t ht
    exact ⟨lo,by omega⟩

theorem missing_length_windows {ρ : ℝ} (rp : 0 < ρ) (rl : ρ < 1)
    {n P : ℕ → ℕ} (orders : Tendsto n atTop atTop)
    (low : ∀ j : ℕ,((j:ℝ)+1)*Real.log (n j) ≤ P j) (A : ℕ) (apos : 0 < A)
    (B k r copies : ℕ) : ∀ᶠ j in atTop,
    let L := closingMixTime ρ (n j)
    let N := 8*A*P j
    let T := P j/10
    let m := P j/2-7*L
    let I := earlyStarts T L B k
    let J := lateStarts N k
    r+copies*(L+1) ≤ I.card ∧ r+A*P j ≤ J.card ∧ T+2*L < m ∧
    (∀ t ∈ I,2*L < t+k ∧ t+k+B < T) ∧
    (∀ t ∈ J,N/2 ≤ t+k ∧ t+k+B ≤ N-L) ∧
    (∀ Q ∈ ({I,J} : Finset (Finset ℕ)),∀ t ∈ Q,t+(k+(B+k)) ≤ N) := by
  have dominates := missing_length_dominates_mix rp rl orders low
    (100+10*copies) (100+10*(r+B+k+copies))
  filter_upwards [dominates] with j h
  exact two_period_geometry_of_dominance apos h

end Erdos64.ExpanderExactCycles
