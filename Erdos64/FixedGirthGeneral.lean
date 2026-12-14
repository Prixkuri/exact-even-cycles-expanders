import Erdos64.IncidenceThreshold
import Erdos64.IncidenceRouteGraph
import Erdos64.FixedGirthDegreeReduction

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph HighEvenGirth
open scoped Classical
universe u

/-- The density consequence of the Liu–Montgomery theorem used by the
paper. Keeping it as a proposition makes the external input explicit. -/
def PowerFreeDensity (D : ℕ) : Prop := ∀ {V : Type u} [Fintype V]
  (G : SimpleGraph V), ¬ HasPowerCycle G → Nat.card G.edgeSet ≤ D*Fintype.card V

/-- Convert the published average-degree threshold to the edge-count
form used here. Empty vertex types are included in the latter. -/
theorem powerFreeDensity_of_average_threshold (d : ℕ)
    (threshold : ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      d*Fintype.card V ≤ 2*Nat.card G.edgeSet → HasPowerCycle G) : PowerFreeDensity.{u} d := by
  intro V _ G free
  cases isEmpty_or_nonempty V with
  | inl empty => simp
  | inr non =>
    have low := mt (threshold G) free
    omega

theorem incidence_threshold_of_density {D : ℕ} (density : PowerFreeDensity.{u} D)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
      (∀ x y, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3) → ¬ HasPowerCycle G →
      ∀ X : Finset V, (X.card:ℝ) ≤ η*Fintype.card V →
      (∀ v (p : (G.induce (↑X : Set V)ᶜ).Walk v v), p.IsCycle → K < p.length) →
      ((∑ v ∈ X, G.degree v:ℕ):ℝ) < ε*Fintype.card V := by
  obtain ⟨η,hη,K,inc⟩ := incidence_threshold_of_packing_bound D ε pos
  refine ⟨η,hη,K,?_⟩
  intro V _ _ _ G _ minG cubic avoid
  apply inc G minG cubic avoid
  intro S k P
  obtain ⟨J,count,_,free⟩ := P.endpoint_graph avoid
  simpa only [count,Fintype.card_coe] using density J free

/-- A single degree cutoff controls the size of the high-vertex set,
uniformly over graphs having a cubic endpoint on every edge. -/
theorem high_vertex_cutoff (η : ℝ) (pos : 0 < η) :
    ∃ b : ℕ, 0 < b ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ x y, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3) →
      ((Finset.univ.filter fun v => b < G.degree v).card:ℝ) ≤ η*Fintype.card V := by
  obtain ⟨b,hb⟩ := exists_nat_gt (6/η)
  have bPos : 0 < (b:ℝ) := (by positivity : 0 < 6/η).trans hb
  refine ⟨b,by exact_mod_cast bPos,?_⟩
  intro V _ _ G _ cubic
  let X := Finset.univ.filter fun v => b < G.degree v
  have row := Finset.sum_le_sum (s := X) (fun v hv => ((Finset.mem_filter.mp hv).2).le)
  have tot := Finset.sum_le_sum_of_subset (f := fun v => G.degree v) (Finset.subset_univ X)
  have edges := edge_count_le_of_degree_three_endpoint (G := G) (fun ⦃x y⦄ => cubic x y)
  rw [G.sum_degrees_eq_twice_card_edges] at tot
  simp only [Finset.sum_const,smul_eq_mul] at row
  have both : X.card*b ≤ 2*G.edgeFinset.card := row.trans tot
  have mass : (X.card:ℝ)*b ≤ 6*Fintype.card V := by exact_mod_cast
    (show X.card*b ≤ 6*Fintype.card V by omega)
  have factor := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mp hb).le (Nat.cast_nonneg (Fintype.card V))
  apply le_of_mul_le_mul_right (a := (b:ℝ)) _ bPos
  linarith only [mass,factor]

/-- The arbitrary-maximum-degree theorem, relative only to the stated
external density theorem. Both the girth and the degree cutoffs are chosen
before the graph. -/
theorem fixed_girth_general_of_density {D : ℕ} (density : PowerFreeDensity.{u} D) :
    ∃ g : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ v, 3 ≤ G.degree v) → HasPowerCycle G := by
  classical
  obtain ⟨η,pos,K,inc⟩ := incidence_threshold_of_density density (1/500) (by norm_num)
  obtain ⟨b,hb,cut⟩ := high_vertex_cutoff.{u} η pos
  obtain ⟨g,close⟩ := fixed_girth_of_light_deletion b hb
  refine ⟨max g (K+1),?_⟩
  intro V _ _ _ G _ large minimum
  have deg (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Nat.card (H.neighborSet v) = H.degree v :=
    Nat.card_eq_fintype_card.trans (H.card_neighborSet_eq_degree v)
  obtain ⟨H,sub,minH,ends⟩ := exists_spanning_subgraph_with_degree_three_endpoint
    (G := G) (fun x => deg G x ▸ minimum x)
  have m (x) : 3 ≤ H.degree x := deg H x ▸ minH x
  have c (x y) (edge : H.Adj x y) : H.degree x = 3 ∨ H.degree y = 3 := by
    simpa only [deg] using ends edge
  have gH := girth_anti sub (not_acyclic_of_min_two (fun x => (by decide : 2 ≤ 3).trans (m x)))
  let X := Finset.univ.filter fun v => b < H.degree v
  suffices HasPowerCycle H by
    obtain ⟨k,hk,v,p,cyc,len⟩ := this
    exact ⟨k,hk,v,p.mapLe sub,cyc.mapLe sub,by simpa using len⟩
  by_contra avoid
  apply avoid
  apply close H (((le_max_left ..).trans large).trans gH) m X
    (fun v off => le_of_not_gt (fun h => off (Finset.mem_filter.mpr ⟨by simp,h⟩)))
  have light := inc H m c avoid X (cut H c) (fun v p hp => by
    let e := Embedding.induce (G := H) (↑X : Set V)ᶜ
    have len := H.girth_le_length (hp.map e.injective (f := e.toHom))
    rw [Walk.length_map] at len
    exact (((le_max_right ..).trans large).trans gH).trans len)
  exact_mod_cast (show (500:ℝ)*(∑ v ∈ X, H.degree v:ℕ) ≤ Fintype.card V by linarith)

end Erdos64.FixedOrdinaryGirth
