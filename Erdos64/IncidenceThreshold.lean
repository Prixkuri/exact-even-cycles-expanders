import Erdos64.IncidenceLayers

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- The degree mass of a small set is sublinear uniformly over graphs
whose dyadic route families have a common linear cardinality bound. -/
theorem incidence_threshold_of_packing_bound (D : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
      (∀ x y, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3) → ¬ HasPowerCycle G →
      (∀ S : Finset V, ∀ j : ℕ, ∀ P : RoutePacking G S (2^(j+1)), P.family.card ≤ D*S.card) →
      ∀ X : Finset V, (X.card:ℝ) ≤ η*Fintype.card V →
      (∀ v (p : (G.induce (↑X : Set V)ᶜ).Walk v v), p.IsCycle → K < p.length) →
      ((∑ v ∈ X, G.degree v:ℕ):ℝ) < ε*Fintype.card V := by
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨q,large⟩ := exists_nat_gt (max 1 (4*Real.log (27/ε)/Real.log 2))
  have hq : 0 < q := by exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<1) ((le_max_left ..).trans_lt large))
  have cmp := (div_lt_iff₀ logPos).mp ((le_max_right ..).trans_lt large)
  have cmp' : Real.log (27/ε) < (q:ℝ)/4*Real.log 2 := by linarith
  let decay := Real.exp (-((q:ℝ)/4 * Real.log 2))
  have decays : 9*decay < ε/3 := by
    have up := Real.exp_lt_exp.mpr cmp'
    rw [Real.exp_log (by positivity)] at up
    dsimp [decay]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have := (div_lt_iff₀ pos).mp up
    linarith
  obtain ⟨h,larger⟩ := exists_nat_gt (45/ε)
  have hhR : 0 < (h:ℝ) := (by positivity : 0 < 45/ε).trans larger
  have hh : 0 < h := by exact_mod_cast hhR
  have shrinks : 15/(h:ℝ) < ε/3 := by
    apply (div_lt_iff₀ hhR).mpr
    have := (div_lt_iff₀ pos).mp larger
    linarith
  let C : ℝ := (6+36*(D:ℝ))*(packingGrowth D q:ℝ)^h
  have growth : 0 < packingGrowth D q := by unfold packingGrowth; omega
  have cPos : 0 < C := by dsimp [C]; positivity
  refine ⟨(ε/3)/C,by positivity,2^(q+1),?_⟩
  intro V _ _ _ G _ minimum cubic avoid route X small long
  have sumBound := incidence_of_packing_bound G D q h hq hh minimum cubic avoid
    (fun S i P => route S i.val P) X long
  let n : ℝ := Fintype.card V
  have nPos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  have first : C*X.card ≤ ε/3*n := by
    calc
      _ ≤ C*(((ε/3)/C)*n) := mul_le_mul_of_nonneg_left small cPos.le
      _ = _ := by field_simp
  have second := mul_lt_mul_of_pos_right shrinks nPos
  have third := mul_lt_mul_of_pos_right decays nPos
  have edges := HighEvenGirth.edge_count_le_of_degree_three_endpoint (G := G) (fun ⦃x y⦄ => cubic x y)
  have eBound : (G.edgeFinset.card:ℝ) ≤ 3*n := by dsimp [n]; exact_mod_cast edges
  have last := mul_le_mul_of_nonneg_right eBound (show 0 ≤ decay from (Real.exp_pos _).le)
  change _ ≤ (6+36*(D:ℝ))*((packingGrowth D q:ℝ)^h*X.card)+15*n/h+3*G.edgeFinset.card*decay at sumBound
  rw [← mul_assoc] at sumBound
  change _ ≤ C*X.card+15*n/h+3*G.edgeFinset.card*decay at sumBound
  change _ < ε*n
  linear_combination sumBound + first + second + third + 3*last

end Erdos64.FixedOrdinaryGirth
