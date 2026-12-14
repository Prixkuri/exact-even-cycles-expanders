import Erdos64.FixedGirthTransversals
import Erdos64.LiuMontgomery.LiuMontgomerySource

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
universe u

/-- An absolute edge-density bound for graphs with no power-of-two cycle. -/
theorem exists_power_free_density : ∃ D : ℕ, PowerFreeDensity.{u} D := by
  classical
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp Erdos63.Numerics.eventually_log_pow_eight_le_half
  obtain ⟨d, _, threshold⟩ := Erdos63.liuMontgomery_finite_even_cycle_intervals_raw.{u} (max L 4)
  refine ⟨d, powerFreeDensity_of_average_threshold d ?_⟩
  intro V _ _ G hd
  have havg : Erdos63.AvgDegreeAtLeast G d := by
    rwa [Erdos63.AvgDegreeAtLeast, G.sum_degrees_eq_twice_card_edges,
      G.edgeFinset_card, ← Nat.card_eq_fintype_card (α := G.edgeSet)]
  obtain ⟨ell, large, interval⟩ := threshold G havg
  apply Erdos63.Numerics.exists_two_pow_of_even_log_interval (N := 2) (by decide)
    (by norm_num; exact (le_max_right L 4).trans large)
    (hL ell ((le_max_left L 4).trans large)) (Erdos63.HasCycleLength G) interval

/-- Sufficiently large ordinary girth forces a power-of-two cycle at minimum degree three. -/
theorem fixed_girth_general :
    ∃ g : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ v, 3 ≤ G.degree v) → HasPowerCycle G := by
  obtain ⟨D, density⟩ := exists_power_free_density.{u}
  exact fixed_girth_general_of_density density

/-- A power-cycle-free graph of minimum degree three has linearly many disjoint short cycles. -/
theorem linear_short_cycle_packing :
    ∃ L : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) → ¬ HasPowerCycle G →
      ∃ P : Finset (Finset V), (∀ s ∈ P, ShortSupport G L s) ∧
        (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ c*Fintype.card V ≤ P.card := by
  obtain ⟨D, density⟩ := exists_power_free_density.{u}
  exact linear_short_cycle_packing_of_density density

end Erdos64.FixedOrdinaryGirth
