import Erdos64.FixedGirthMidpoints

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- Case B of the fixed ordinary girth theorem. The order of the graph
is unrestricted once the degree cap and the density margin are fixed. -/
theorem fixed_girth_above_three (b : ℕ) (hb : 0 < b) (η : ℝ) (pos : 0 < η)
    (small : η ≤ 1/100) :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ x, G.degree x ≤ b) →
    (3+η)*Fintype.card V ≤ 2*G.edgeFinset.card → HasPowerCycle G := by
  classical
  let c := 3/2+η/4
  have high : 3/2 < c := by dsimp [c]; linarith
  obtain ⟨g₁,extract⟩ := expansion_with_fixed_incidence (3+η) c
    (by linarith) (by linarith) (by dsimp [c]; linarith)
  obtain ⟨g₂,n₁,close⟩ := power_cycle_from_separated_core b hb
  obtain ⟨g₃,n₂,robust⟩ := separated_short_cycle_after_deletion b _ hb le_rfl
  obtain ⟨n₃,loss⟩ := Filter.eventually_atTop.1 (eventual_deletion_budget 1 (4*b/η)
    (by norm_num) (by positivity))
  refine ⟨max (max g₁ (max g₂ g₃)) (max n₁ (max n₂ n₃)),?_⟩
  intro V _ _ _ G _ big cap avg
  have gg := (le_max_left ..).trans big
  obtain ⟨H,non,order,inc,glob,loc⟩ := extract V G b ((le_max_left ..).trans gg) cap avg
  have nn := ((le_max_right ..).trans big).trans order
  apply close G H c non (((le_max_left ..).trans (le_max_right ..)).trans gg)
    ((le_max_left ..).trans nn) cap high inc glob loc
  let J := G.induce (H : Set V)
  let e := Embedding.induce (G := G) (H : Set V)
  letI : Nonempty ↥(H : Set V) := ⟨⟨non.choose,non.choose_spec⟩⟩
  have incidence := induced_incidence_bound G H (fun S h => le_trans
    (mul_le_mul_of_nonneg_right (by linarith : (149/100:ℝ) ≤ c) (Nat.cast_nonneg _)) (inc S h))
  have minJ (v : ↥H) : 2 ≤ J.degree v := by
    have lower := incidence {v}
    have sum := local_degree_sum J {v}
    simp only [Finset.card_singleton,Finset.sum_singleton] at lower sum
    change 149*1+100*(insideEdges J (Finset.univ \ {v})).card ≤ 100*J.edgeFinset.card at lower
    omega
  have maxJ (v : ↥H) : J.degree v ≤ b := by
    have h := Fintype.card_le_of_injective _ (e.mapNeighborSet v).injective
    simp only [card_neighborSet_eq_degree] at h
    exact h.trans (cap _)
  obtain ⟨v,p,hp,len⟩ := J.exists_girth_eq_length.mpr (HighEvenGirth.not_acyclic_of_min_two minJ)
  have girth : G.girth ≤ J.girth := by simpa [len] using G.girth_le_length (hp.map e.injective (f := e.toHom))
  intro avoid X bound
  have finish := robust J ((((le_max_right ..).trans (le_max_right ..)).trans gg).trans girth)
    (by simpa using ((le_max_left ..).trans (le_max_right ..)).trans nn)
    minJ maxJ avoid (separated_of_incidence G H c high inc) X (by simpa using bound)
  have density := inc H (Finset.Subset.refl H)
  rw [inside_card] at density
  change c*H.card ≤ (J.edgeFinset.card:ℝ)-_ at density
  have dense : c*H.card ≤ (J.edgeFinset.card:ℝ) := by
    linarith [show (0:ℝ) ≤ (insideEdges G (H \ H)).card by positivity]
  have cost := loss H.card (((le_max_right ..).trans (le_max_right ..)).trans nn)
  rw [one_mul] at cost
  have xBound := (Nat.cast_le.mpr bound).trans (Nat.floor_le (Real.exp_pos _).le)
  have used := (mul_le_mul_of_nonneg_left xBound (by positivity : (0:ℝ) ≤ 4*b/η)).trans cost
  rw [div_mul_eq_mul_div, div_le_iff₀ pos] at used
  dsimp only [c] at dense
  have combine (n E d x : ℝ) (h : (3/2+η/4)*n ≤ E) (k : 4*d*x ≤ n*η) :
      3*n+2*(d*x) ≤ 2*E := by linear_combination 2*h+k/2
  have room : 3*H.card+2*(b*X.card) ≤ 2*J.edgeFinset.card := by
    exact_mod_cast (show 3*(H.card:ℝ)+2*(b*X.card) ≤ 2*J.edgeFinset.card by
      exact combine _ _ _ _ dense used)
  have cardH : Fintype.card ↥(H : Set V) = H.card := Fintype.card_coe H
  rw [cardH] at finish
  have cycle := finish (by omega)
  let kept (d : DecidableEq ↥H) : Set ↥H :=
    letI := d
    ↑(Finset.univ \ X)
  have same : kept (fun a b => Classical.propDecidable (a=b)) =
      kept (fun a b => a.instDecidableEq b) := congrArg kept (Subsingleton.elim _ _)
  obtain ⟨t,ht,h⟩ := cycle
  refine ⟨t,ht,?_⟩
  change HasCycleLength (J.induce (kept (fun a b => a.instDecidableEq b))) t
  rw [← same]
  exact h

end Erdos64.FixedOrdinaryGirth
