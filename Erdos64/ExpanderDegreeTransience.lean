import Erdos64.ExpanderDegreePairPaths

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph MeasureTheory ExpanderExactCycles
open scoped Classical ENNReal
open private segment segment_integral segment_measurable traj_fixed from Erdos64.ExpanderDegreeWalkLaw
open private segment_last from Erdos64.ExpanderDegreePairPaths
open private localWalkMean_mono_on_traces localWalkMean_const from Erdos64.ExpanderEscapeArcs

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]

theorem halfPath_vertex_measure (u v : V) (t : ℕ) :
    halfPathMeasure G u {z | z t = v} = ENNReal.ofReal
      (localWalkMean (lazySuccessors G) (localHalfLazy G) t u
        (fun xs ↦ eventIndicator (xs[t]? = some v))) := by
  have ms : MeasurableSet {z : ℕ → V | z t = v} :=
    (measurable_pi_apply (X := fun _ : ℕ ↦ V) t) (measurableSet_singleton v)
  rw [← lintegral_indicator_one ms]
  let f (xs : List V) := eventIndicator (xs[t]? = some v)
  have nn (xs) : 0 ≤ f xs := by
    unfold f eventIndicator
    split <;> norm_num
  rw [← segment_integral G 0 t (fun _ ↦ u) f nn]
  apply lintegral_congr
  intro z
  by_cases h : z t = v <;> simp [f,eventIndicator,segment_last,h]

/-- The degree-weighted heat-kernel estimate gives transience at every
starting vertex, simultaneously for every finite set of vertices. -/
theorem halfPath_finitely_visits {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localHalfLazy G) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ^t * Real.sqrt ((G.degree v : ℝ)/G.degree u))
    (u : V) :
    ∀ᵐ z ∂halfPathMeasure G u, ∀ S : Finset V, Set.Finite {t | z t ∈ S} := by
  have single (v : V) : ∀ᵐ z ∂halfPathMeasure G u, Set.Finite {t | z t = v} := by
    apply ae_finite_setOf_mem (s := fun t : ℕ ↦ {z : ℕ → V | z t = v})
    simp_rw [halfPath_vertex_measure G]
    apply ne_of_lt
    calc
      _ ≤ ∑' t : ℕ, (ENNReal.ofReal ρ)^t * ENNReal.ofReal (Real.sqrt ((G.degree v : ℝ)/G.degree u)) := by
        apply ENNReal.tsum_le_tsum
        intro t
        rw [← ENNReal.ofReal_pow hn, ← ENNReal.ofReal_mul (pow_nonneg hn t)]
        exact ENNReal.ofReal_le_ofReal (heat t u v)
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
        have hq : ENNReal.ofReal ρ < 1 := by
          rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
          exact hlt
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq)) ENNReal.ofReal_lt_top
  filter_upwards [ae_all_iff.mpr single] with z hz
  intro S
  apply (S.finite_toSet.biUnion (fun v _ ↦ hz v)).subset
  intro t ht
  exact Set.mem_iUnion₂.mpr ⟨z t, ht, rfl⟩

theorem halfPath_valid_steps (u : V) :
    ∀ᵐ z ∂halfPathMeasure G u, ∀ i, z i = z (i+1) ∨ G.Adj (z i) (z (i+1)) := by
  apply ae_all_iff.mpr
  intro i
  let R (a b : V) := a = b ∨ G.Adj a b
  let bad (xs : List V) := eventIndicator (¬ xs.IsChain R)
  have nn (xs) : 0 ≤ bad xs := by
    unfold bad eventIndicator
    split <;> norm_num
  have valid (a b) (mem : b ∈ lazySuccessors G a) : R a b := by
    simpa [R,lazySuccessors,eq_comm] using mem
  have bound : localWalkMean (lazySuccessors G) (localHalfLazy G) (i+1) u bad ≤ 0 := by
    rw [← localWalkMean_const (localHalfLazy_row G Fact.out) (i+1) u 0]
    exact localWalkMean_mono_on_traces (localHalfLazy_nonneg G) valid
      (fun xs _ _ chain ↦ by simp [bad,eventIndicator,chain])
  have zero : ∫⁻ z, ENNReal.ofReal (bad (segment 0 (i+1) z)) ∂halfPathMeasure G u = 0 := by
    unfold halfPathMeasure
    rw [segment_integral G 0 (i+1) (fun _ ↦ u) bad nn]
    exact ENNReal.ofReal_eq_zero.mpr bound
  have ae := (lintegral_eq_zero_iff (segment_measurable 0 (i+1) (fun l ↦ ENNReal.ofReal (bad l)))).mp zero
  have lastStep (a n : ℕ) (z : ℕ → V) (chain : (segment a (n+1) z).IsChain R) :
      R (z (a+n)) (z (a+n+1)) := by
    induction n generalizing a with
    | zero =>
      change List.IsChain R [z a, z (a+1)] at chain
      exact (List.isChain_cons_cons.mp chain).1
    | succ n ih =>
      change List.IsChain R (z a :: segment (a+1) (n+1) z) at chain
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) chain.tail
  filter_upwards [ae] with z hz
  have chain : (segment 0 (i+1) z).IsChain R := by
    by_contra h
    simp [bad,eventIndicator,h] at hz
  simpa [R] using lastStep 0 i z chain

/-- Almost every trajectory starts at the prescribed vertex, follows legal
steps, and has a tail disjoint from each finite set. -/
theorem halfPath_transient_trace {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localHalfLazy G) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ^t * Real.sqrt ((G.degree v : ℝ)/G.degree u))
    (u : V) :
    ∀ᵐ z ∂halfPathMeasure G u, z 0 = u ∧
      (∀ i, z i = z (i+1) ∨ G.Adj (z i) (z (i+1))) ∧
      ∀ S : Finset V, ∃ k : ℕ, ∀ t > k, z t ∉ S := by
  have initial : ∀ᵐ z ∂halfPathMeasure G u, z 0 = u :=
    (traj_fixed G 0 (fun _ ↦ u)).mono (fun _ h ↦ congrFun h ⟨0,by simp⟩)
  filter_upwards [initial,halfPath_valid_steps G u,halfPath_finitely_visits G hn hlt heat u]
    with z start steps visits
  refine ⟨start,steps,fun S ↦ ?_⟩
  obtain ⟨k,hk⟩ := (visits S).bddAbove
  exact ⟨k,fun t ht mem ↦ ht.not_ge (hk mem)⟩

end Erdos64.ExpanderDegreeMoments
