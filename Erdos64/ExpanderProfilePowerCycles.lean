import Erdos64.ExpanderProfileEvenWindow
import Erdos64.FixedGirthConclusion

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical
open private support_size from Erdos64.FixedGirthPacking

/-- The linear short-cycle packing yields the vertex density used by the
window theorem, via the union of the disjoint supports. -/
theorem exists_short_cycle_vertex_density_of_no_power_cycle :
    ∃ m₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 0 < n →
      (∀ u, 3 ≤ G.degree u) → ¬ HasPowerCycle G →
      η*n ≤ ({u | RootOnShortCycle G u m₀} : Set (Fin n)).ncard := by
  obtain ⟨L,η,ηpos,pack⟩ := Erdos64.FixedOrdinaryGirth.linear_short_cycle_packing
  refine ⟨L,η,ηpos,fun {n} G np minimum absent ↦ ?_⟩
  letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  letI : DecidableEq (Fin n) := Classical.decEq _
  obtain ⟨P,short,disjoint,count⟩ := pack G minimum absent
  let U := P.biUnion id
  have subset : (U : Set (Fin n)) ⊆ {u | RootOnShortCycle G u L} := by
    intro u hu
    obtain ⟨s,hs,hu⟩ := mem_biUnion.mp hu
    obtain ⟨v,c,cyc,len,rfl⟩ := short s hs
    exact ⟨v,c,cyc,len,List.mem_of_mem_tail (List.mem_toFinset.mp hu)⟩
  have bound : P.card ≤ U.card := by
    rw [show U.card = ∑ s ∈ P, s.card from card_biUnion disjoint]
    calc
      _ = ∑ _ ∈ P, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun s hs ↦ card_pos.mpr (support_size (short s hs)).1)
  have roots := Set.ncard_le_ncard subset
  rw [Set.ncard_coe_finset] at roots
  simpa only [Fintype.card_fin] using count.trans (Nat.cast_le.mpr (bound.trans roots))

private theorem exists_power_in_real_window {lower upper : ℝ} (lo : 2 ≤ lower)
    (room : 4*lower ≤ upper) :
    ∃ j ≥ 2, Even (2^j : ℕ) ∧ lower ≤ ((2^j : ℕ):ℝ) ∧ ((2^j : ℕ):ℝ) ≤ upper := by
  let q := ⌈lower⌉₊
  have qlo := Nat.le_ceil lower
  have qp : 2 ≤ q := by exact_mod_cast lo.trans qlo
  have hlog : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by simpa using qp)
  let j := (Nat.log 2 q)+1
  have qlt : q < 2^j := Nat.lt_pow_succ_log_self (by decide) q
  have upper' : (2^j : ℕ) ≤ 2*q := by
    rw [show j = Nat.log 2 q+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  refine ⟨j,by dsimp [j]; omega,?_,qlo.trans (Nat.cast_le.mpr qlt.le),?_⟩
  · change Even (2^(Nat.log 2 q+1) : ℕ)
    simp [pow_succ']
  · have ceil := (Nat.ceil_lt_add_one (show 0 ≤ lower by linarith)).le
    have bound : ((2^j : ℕ):ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast upper'
    linarith

/-- A window whose lower scale grows and is little-o of the square-root
scale forces a power cycle without assuming short-cycle density. -/
theorem eventually_hasPowerCycle_of_profile_windows {D : ℕ} {p : ℕ → ℝ} {scale : ℕ → ℝ}
    (windows : ∀ m₀ η, 0 < η → ExactProfileEvenCycleWindow D p η m₀ scale)
    (grows : Tendsto scale atTop atTop)
    (small : Tendsto (fun n ↦ scale n / Real.sqrt n) atTop (𝓝 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      3 ≤ n → G.Connected → (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) →
      (∀ u, 3 ≤ G.degree u ∧ G.degree u ≤ D) → EdgeExpansionProfile G p → HasPowerCycle G := by
  obtain ⟨m₀,η,ηpos,density⟩ := exists_short_cycle_vertex_density_of_no_power_cycle
  obtain ⟨C,cp,c,cp',N,win⟩ := windows m₀ η ηpos
  have cut₁ := grows.eventually_ge_atTop (2/C)
  have cut₂ := small.eventually_lt_const (show 0 < c/(4*C) by positivity)
  obtain ⟨n₀,all⟩ := eventually_atTop.mp (cut₁.and cut₂)
  refine ⟨max N n₀,fun n hn G size conn deleted degrees profile ↦ ?_⟩
  by_contra absent
  obtain ⟨large,ratio⟩ := all n ((le_max_right ..).trans hn)
  have lo : 2 ≤ C*scale n := by
    simpa only [mul_comm] using (div_le_iff₀ cp).mp large
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have room : 4*(C*scale n) ≤ c*Real.sqrt n := by
    have h := (div_lt_div_iff₀ (Real.sqrt_pos.mpr np) (show 0 < 4*C by positivity)).mp ratio
    linarith only [h,show 4*(C*scale n) = scale n*(4*C) by ring]
  obtain ⟨j,hj,even,lower,upper⟩ := exists_power_in_real_window lo room
  exact absent ⟨j,hj,win n ((le_max_left ..).trans hn) G
    ⟨size,conn,deleted,degrees,profile,density G (by omega) (fun u ↦ (degrees u).1) absent⟩
    (2^j) even lower upper⟩

/-- The power isoperimetric profiles in dimension greater than four force
a power cycle in sufficiently large eligible graphs. -/
theorem eventually_hasPowerCycle_of_power_profile {D : ℕ} {κ d : ℝ}
    (dp : 0 < D) (kp : 0 < κ) (dim : 4 < d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      3 ≤ n → G.Connected → (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) →
      (∀ u, 3 ≤ G.degree u ∧ G.degree u ≤ D) →
      EdgeExpansionProfile G (powerExpansionProfile κ (1/d)) → HasPowerCycle G := by
  have positive : 0 < d := by linarith
  have dp' : 0 < 2*(1/d) := by positivity
  have small : 4*(1/d) < 1 := by rw [mul_one_div]; exact (div_lt_one positive).mpr dim
  have orders : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine eventually_hasPowerCycle_of_profile_windows
    (fun m η h ↦ exact_power_profile_even_cycle_window (m₀ := m) dp kp (one_div_pos.mpr positive) small h)
    ((tendsto_rpow_atTop dp').comp orders) ?_
  have exp : 0 < 1/2-2*(1/d) := by linarith
  refine ((tendsto_rpow_neg_atTop exp).comp orders).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow,← Real.rpow_sub np]
  rw [show -(1/2-2*(1/d)) = 2*(1/d)-1/2 by ring]
  rfl

/-- The logarithmic profile forces a power cycle without separately
assuming density on short cycles. -/
theorem eventually_hasPowerCycle_of_log_profile {D : ℕ} {κ a : ℝ}
    (dp : 0 < D) (kp : 0 < κ) (an : 0 ≤ a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      3 ≤ n → G.Connected → (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) →
      (∀ u, 3 ≤ G.degree u ∧ G.degree u ≤ D) →
      EdgeExpansionProfile G (logExpansionProfile κ a) → HasPowerCycle G := by
  have orders : Tendsto (fun n : ℕ ↦ 2*(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      tendsto_natCast_atTop_atTop
  refine eventually_hasPowerCycle_of_profile_windows
    (fun m η h ↦ exact_log_profile_even_cycle_window (m₀ := m) dp kp an h)
    ((tendsto_rpow_atTop (show 0 < 2*a+1 by positivity)).comp (Real.tendsto_log_atTop.comp orders)) ?_
  have asymptotic := isLittleO_log_rpow_rpow_atTop (2*a+1) (show (0:ℝ) < 1/2 by norm_num)
  have ratio := (asymptotic.tendsto_div_nhds_zero.comp orders).const_mul ((2:ℝ)^(1/2:ℝ))
  rw [mul_zero] at ratio
  refine ratio.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_eq_rpow,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) np.le]
  field_simp

end Erdos64.ExpanderExactCycles
