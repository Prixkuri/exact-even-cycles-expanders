import Erdos64.ExpanderDegreePairCollisions

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset Filter Topology
open scoped Classical

noncomputable def degreeCollisionScale {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  1 / Real.sqrt (∑ u, (degreeMass G u)^2)

def DegreeEligible {n : ℕ} (G : SimpleGraph (Fin n)) (α A h η : ℝ) (m : ℕ) : Prop :=
  3 ≤ n ∧ G.Connected ∧ (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) ∧
  (∀ u, 3 ≤ G.degree u) ∧ (∑ u, (G.degree u : ℝ)^(1+α)) ≤ A*n ∧
  (∀ T : Finset (Fin n), 2*setVolume G T ≤ setVolume G univ →
    h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set (Fin n))).ncard) ∧
  η*n ≤ ((univ.filter (fun u ↦ RootOnShortCycle G u m)).card : ℝ)

/-- The degree-moment statement of §6.19 with the upper endpoint
given by the inverse Euclidean norm of the stationary degree law. -/
def ExactDegreeEvenCycleWindow (α A h η : ℝ) (m : ℕ) : Prop :=
  ∃ C > 0, ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
    DegreeEligible G α A h η m → ∀ P : ℕ, Even P → C * Real.log n ≤ P →
      (P : ℝ) ≤ c * degreeCollisionScale G → HasCycleLength G P

theorem exists_degree_missing_lengths {α A h η : ℝ} {m : ℕ}
    (failure : ¬ ExactDegreeEvenCycleWindow α A h η m) :
    ∃ (n : ℕ → ℕ) (G : ∀ j,SimpleGraph (Fin (n j))) (P : ℕ → ℕ),
      ∀ j, j + 2 ≤ n j ∧ DegreeEligible (G j) α A h η m ∧ Even (P j) ∧
        ((j : ℝ) + 1) * Real.log (n j) ≤ P j ∧
        ((j : ℝ) + 1) * P j ≤ degreeCollisionScale (G j) ∧ ¬ HasCycleLength (G j) (P j) := by
  have missing (j : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (P : ℕ),
      j + 2 ≤ n ∧ DegreeEligible G α A h η m ∧ Even P ∧
        ((j : ℝ) + 1) * Real.log n ≤ P ∧ ((j : ℝ) + 1) * P ≤ degreeCollisionScale G ∧
        ¬ HasCycleLength G P := by
    by_contra! none
    have pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    apply failure
    refine ⟨(j : ℝ) + 1,pos,1 / ((j : ℝ) + 1),by positivity,j+2,?_⟩
    intro n hn G eligible P even lo hi
    apply none n G P hn eligible even lo
    rw [one_div,inv_mul_eq_div] at hi
    simpa only [mul_comm] using (le_div_iff₀ pos).mp hi
  choose n G P facts using missing
  exact ⟨n,G,P,facts⟩

theorem missing_degree_horizon_small {n P : ℕ → ℕ} [∀ j, Nonempty (Fin (n j))]
    (G : ∀ j,SimpleGraph (Fin (n j))) (mind : ∀ j u, 3 ≤ (G j).degree u)
    (pp : ∀ᶠ j in atTop,0 < P j)
    (high : ∀ j : ℕ,((j:ℝ)+1)*P j ≤ degreeCollisionScale (G j)) (A : ℕ) :
    Tendsto (fun j ↦ ((A*P j+1 : ℕ) : ℝ)^2 * (∑ u,(degreeMass (G j) u)^2)) atTop (𝓝 0) := by
  have limit := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (((A:ℝ)+1)^2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · filter_upwards with j
    positivity
  filter_upwards [pp] with j hj
  let χ := ∑ u,(degreeMass (G j) u)^2
  have χpos : 0 < χ := (by positivity : (0 : ℝ) < 1/(Fintype.card (Fin (n j)) : ℝ)).trans_le
    (degreeCollisionMass_lower (G j) (mind j))
  have pn : 1 ≤ (P j:ℝ) := by exact_mod_cast hj
  have hi : ((j:ℝ)+1)*P j*Real.sqrt χ ≤ 1 := (le_div_iff₀ (Real.sqrt_pos.mpr χpos)).mp (high j)
  have sq := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow,Real.sq_sqrt χpos.le,one_pow] at sq
  have dom : (A:ℝ)*P j+1 ≤ ((A:ℝ)+1)*P j := by linarith
  have dsq := pow_le_pow_left₀ (by positivity) dom 2
  change _ ≤ ((A:ℝ)+1)^2*(1/((j:ℝ)+1))^2
  push_cast
  rw [div_pow,one_pow,mul_one_div]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (((A:ℝ)+1)*P j)^2 * χ * ((j:ℝ)+1)^2 := by gcongr
    _ = ((A:ℝ)+1)^2 * ((((j:ℝ)+1)*P j)^2*χ) := by ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left sq (by positivity)

theorem degree_horizon_linear_small {n L : ℕ → ℕ} [∀ j, Nonempty (Fin (n j))]
    (G : ∀ j,SimpleGraph (Fin (n j))) (mind : ∀ j u, 3 ≤ (G j).degree u)
    (small : Tendsto (fun j ↦ (L j : ℝ)^2*(∑ u,(degreeMass (G j) u)^2)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (L j : ℝ)/n j) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
  · filter_upwards with j
    positivity
  filter_upwards with j
  have sq : (L j : ℝ) ≤ (L j : ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (L j)
  have mass := degreeCollisionMass_lower (G j) (mind j)
  rw [Fintype.card_fin] at mass
  rw [div_eq_mul_one_div]
  exact mul_le_mul sq mass (by positivity) (by positivity)

end Erdos64.ExpanderDegreeMoments
