import Erdos64.ExpanderDegreeCycleNetwork

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph MeasureTheory ExpanderExactCycles Finset Filter
open scoped Classical ENNReal
open private prefix_hit from Erdos64.ExpanderDegreeTraceRoutes

variable {V P ι : Type} [Fintype P] [Fintype ι] [DecidableEq V]

theorem CycleSampleWindow.exit_of_route (G : SimpleGraph V) (root : P ↪ V)
    (z : ι → ℕ → V) {k L : ℕ} (good : CycleSampleWindow G root z k L)
    {a b : P} (ne : a ≠ b)
    (route : RoutedExits G (root a) (root b) (univ.map root \ {root a,root b}) k L
      ((univ : Finset ι).toList.map (fun i ↦ tracePrefix (z i) L))) :
    ∃ c : ShoreExit V ι, c.routes G (univ.map root \ {root a,root b}) (root a) (root b) ∧
      c.tailEvent z := by
  classical
  let labels := (univ : Finset ι).toList
  have eq : insert (root a) (insert (root b) (univ.map root \ {root a,root b})) = univ.map root := by
    have ha : root a ∈ univ.map root := mem_map.mpr ⟨a,mem_univ _,rfl⟩
    have hb : root b ∈ univ.map root := mem_map.mpr ⟨b,mem_univ _,rfl⟩
    ext v
    by_cases va : v = root a <;> by_cases vb : v = root b <;> simp_all
  apply shore_exit_of_routed_prefix G labels z k L (by simpa only [labels,List.map_map,Function.comp_def] using route)
  · rw [List.pairwise_map]
    exact (nodup_toList _).imp (fun h ↦ good.1 _ _ h)
  · intro w hw t ht hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    obtain ⟨xs,hxs,ha⟩ := List.mem_flatten.mp hit
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hxs
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp ha
    have bound : s ≤ k+1 := by
      have h := (List.getElem?_eq_some_iff.mp hs).1
      simpa [tracePrefix,Nat.lt_succ_iff] using h
    exact good.2.2.1 i t ht j s bound (prefix_hit hs).symm
  · rw [eq]
    exact good.2.1

omit [DecidableEq V] in
/-- Outside a null set, every exit tuple realized by the sample has
a positive probability of its own. This selects all matched pairs in
one network before extracting any of their probability bounds. -/
theorem ae_positive_realized_exits [Countable V] [MeasurableSpace V]
    (μ : Measure (ι → ℕ → V)) :
    ∀ᵐ z ∂μ, ∀ c : ShoreExit V ι, c.tailEvent z → 0 < μ {w | c.tailEvent w} := by
  apply ae_all_iff.mpr
  intro c
  by_cases h : 0 < μ {w | c.tailEvent w}
  · exact Eventually.of_forall (fun _ _ ↦ h)
  · have zero := le_antisymm (le_of_not_gt h) (zero_le _)
    have outside : ∀ᵐ w ∂μ, ¬ c.tailEvent w := by simpa only [ae_iff,not_not] using zero
    exact outside.mono (fun _ hno hc ↦ (hno hc).elim)

theorem positive_cycle_matched_exits [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]
    (root : P ↪ V) (start : ι → V) {k L : ℕ} (lt : k < L)
    (positive : 0 < halfFamilyMeasure G start {z | CycleSampleWindow G root z k L}) :
    ∃ (H : Finset V) (N : V ⊕ P → Finset V),
      (∀ i, MatchablePorts H N {i}) ∧
      (∃ B, MatchablePorts H N B ∧ 3 ≤ B.card) ∧
      ∀ i j, i ≠ j → InPortTriple (MatchablePorts H N) i j →
      ∃ c : ShoreExit V ι, c.routes G (univ.map root \ {root i,root j}) (root i) (root j) ∧
        0 < halfFamilyMeasure G start {z | c.tailEvent z} := by
  obtain ⟨z,good,all⟩ : ∃ z, CycleSampleWindow G root z k L ∧
      ∀ c : ShoreExit V ι, c.tailEvent z → 0 < halfFamilyMeasure G start {w | c.tailEvent w} := by
    by_contra fail
    have outside : ∀ᵐ z ∂halfFamilyMeasure G start, ¬ CycleSampleWindow G root z k L :=
      (ae_positive_realized_exits (halfFamilyMeasure G start)).mono
        (fun z hz good ↦ fail ⟨z,good,hz⟩)
    exact positive.ne' (by simpa only [ae_iff,not_not] using outside)
  let ss := (univ : Finset ι).toList.map (fun i ↦ tracePrefix (z i) L)
  obtain ⟨cut,single,rank,route⟩ := good.2.2.2 L lt
  let ps := ss.map (fun xs ↦ xs.take (cut xs+1))
  let H := ps.flatten.toFinset \ (univ.map root ∪ (ps.filterMap List.getLast?).toFinset)
  let N := portNetworkOptions (sampleGraph G ps) ps.flatten.toFinset root
  refine ⟨H,N,single,rank,fun i j ne pair ↦ ?_⟩
  obtain ⟨c,routed,tail⟩ := good.exit_of_route G root z ne (route i j ne pair)
  exact ⟨c,routed,all c tail⟩

end Erdos64.ExpanderDegreeMoments
