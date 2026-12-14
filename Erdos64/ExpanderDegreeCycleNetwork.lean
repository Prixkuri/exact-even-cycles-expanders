import Erdos64.ExpanderDegreeCycleSamples

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph MeasureTheory ExpanderExactCycles Finset Filter
open scoped Classical
open private prefix_at prefix_hit prefix_mem from Erdos64.ExpanderDegreeTraceRoutes
open private finite_rootedBall from Erdos64.ExpanderEscapeArcs
open private trace_distance from Erdos64.ExpanderDegreeShoreLaw

variable {V : Type} {P ι : Type} [Fintype P] [Fintype ι] [DecidableEq V]

/-- The finite prefix network has the required matching rank and routes,
and retains the confinement information shared by all horizons. -/
def CycleSampleWindow (G : SimpleGraph V) (root : P ↪ V) (z : ι → ℕ → V)
    (k L : ℕ) : Prop :=
  (∀ i j, i ≠ j → ∀ s t, z i s = z j t → s ≤ k ∧ t ≤ k) ∧
  (∀ i t, z i (t+1) ∉ univ.map root) ∧
  (∀ i t, L < t → ∀ j s, s ≤ k+1 → z i t ≠ z j s) ∧
  ∀ n > k,
    let ss := (univ : Finset ι).toList.map (fun i ↦ tracePrefix (z i) n)
    ∃ cut : List V → ℕ,
      let I := samplePorts G root (ss.map (fun xs ↦ xs.take (cut xs+1)))
      (∀ i, I {i}) ∧ (∃ B, I B ∧ 3 ≤ B.card) ∧
      ∀ i j, i ≠ j → InPortTriple I i j →
        RoutedExits G (root i) (root j) (univ.map root \ {root i,root j}) k L ss

theorem cycleSampleWindow_of_traces (G : SimpleGraph V) (root : P ↪ V) (z : ι → ℕ → V)
    (k L : ℕ) (labels : ∀ i, ∃ a, z i 0 = root a)
    (each : ∀ a, ∃ i, z i 0 = root a)
    (valid : ∀ i t, z i t = z i (t+1) ∨ G.Adj (z i t) (z i (t+1)))
    (safe : ∀ i t, z i (t+1) ∉ univ.map root)
    (cover : ∀ T : Finset V, T.card ≤ 2 → ∃ i, ∀ t, z i t ∉ T)
    (early : ∀ i j, i ≠ j → ∀ s t, z i s = z j t → s ≤ k ∧ t ≤ k)
    (away : ∀ i t, L < t → ∀ j s, s ≤ k+1 → z i t ≠ z j s) :
    CycleSampleWindow G root z k L := by
  refine ⟨early,safe,away,fun n hn ↦ ?_⟩
  let ss := (univ : Finset ι).toList.map (fun i ↦ tracePrefix (z i) n)
  have hh (i : ι) : (tracePrefix (z i) n).head? = some (z i 0) := by
    rw [List.head?_eq_getElem?,prefix_at _ _ _ (Nat.zero_le _)]
  apply common_sample_port_exits G root ss k L
  · intro xs hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [List.isChain_iff_getElem]
    intro t ht
    simpa only [tracePrefix,List.getElem_ofFn] using valid i t
  · intro xs hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simpa only [hh,Option.some.injEq] using labels i
  · intro a
    obtain ⟨i,hi⟩ := each a
    exact ⟨_,List.mem_map_of_mem (by simp), (hh i).trans (congrArg some hi)⟩
  · intro xs hx a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp ha
    have h : (tracePrefix (z i) n)[t+1]? = some a := by simpa [List.getElem?_tail] using ht
    exact prefix_hit h ▸ safe i t
  · intro T small
    obtain ⟨i,hi⟩ := cover T small
    refine ⟨tracePrefix (z i) n,List.mem_map_of_mem (by simp),fun a ha ↦ ?_⟩
    obtain ⟨t,ht⟩ := prefix_mem ha
    exact ht ▸ hi t
  · intro xs hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simpa [tracePrefix] using Nat.succ_lt_succ hn
  · rw [List.pairwise_map]
    exact (nodup_toList _).imp (by
      rintro i j ne ⟨s,t,a,late,hs,ht⟩
      have bound := early i j ne s t ((prefix_hit hs).trans (prefix_hit ht).symm)
      exact late.elim (not_lt_of_ge bound.1) (not_lt_of_ge bound.2))
  · intro xs hx t a ht hit mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pref,hpref,ha⟩ := List.mem_flatten.mp mem
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hpref
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (show ys ∈ ss from hy)
    obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp ha
    have small : s < k+2 := (List.getElem?_eq_some_iff.mp hs).1.trans_le (List.length_take_le ..)
    rw [List.getElem?_take_of_lt small] at hs
    exact away i t ht j s (by omega) ((prefix_hit hit).trans (prefix_hit hs).symm)

theorem cycleSampleWindow_positive [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]
    (root : P ↪ V) (start : ι → V) (roots : ∀ i, start i ∈ univ.map root)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (positive : 0 < halfFamilyMeasure G start {z |
      (∀ i t, z i (t+1) ∉ univ.map root) ∧
      (∀ T : Finset V, T.card ≤ 2 → ∃ i, ∀ t, z i t ∉ T) ∧
      ∀ r ∈ univ.map root, ∃ i, z i 0 = r}) :
    ∃ k L : ℕ, k < L ∧ 0 < halfFamilyMeasure G start {z | CycleSampleWindow G root z k L} := by
  let E : Set (ι → ℕ → V) := {z | (∀ i t, z i (t+1) ∉ univ.map root) ∧
    (∀ T : Finset V, T.card ≤ 2 → ∃ i, ∀ t, z i t ∉ T) ∧
    ∀ r ∈ univ.map root, ∃ i, z i 0 = r}
  obtain ⟨k,early⟩ := halfFamily_cutoff G start E positive meeting
  let W := (univ.map root).biUnion (fun r ↦ (finite_rootedBall G r (k+1)).toFinset)
  obtain ⟨L,away⟩ := halfFamily_positive_uniform_last_visit G start transient W early
  refine ⟨k,max (k+1) L,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
    away.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [halfFamily_ae_legal G start transient meeting] with z law hz
  obtain ⟨⟨⟨safe,cover,each⟩,cutoff⟩,off⟩ := hz
  refine cycleSampleWindow_of_traces G root z k _ ?_ ?_ (fun i ↦ (law.1 i).2.1)
    safe cover cutoff ?_
  · intro i
    obtain ⟨a,_,eq⟩ := mem_map.mp (roots i)
    exact ⟨a,(law.1 i).1.trans eq.symm⟩
  · exact fun a ↦ each (root a) (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
  · intro i t ht j s hs same
    apply off i t ((le_max_right _ _).trans_lt ht)
    rw [same]
    refine mem_biUnion.mpr ⟨start j,roots j,?_⟩
    have near := (trace_distance G (law.1 j) s).trans (show (s : ENat) ≤ ((k+1 : ℕ) : ENat) by exact_mod_cast hs)
    simpa [rootedBall] using near

end Erdos64.ExpanderDegreeMoments
