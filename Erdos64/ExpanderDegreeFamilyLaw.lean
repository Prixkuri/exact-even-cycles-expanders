import Erdos64.ExpanderDegreeRestart
import Mathlib.Probability.Independence.Basic

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]
    {ι : Type*} [Fintype ι] (root : ι → V)

noncomputable def halfFamilyMeasure : Measure (ι → ℕ → V) :=
  Measure.pi (fun i ↦ halfPathMeasure G (root i))

private local instance (i : ι) : IsProbabilityMeasure (halfPathMeasure G (root i)) :=
  halfPath_probability G (root i)

instance halfFamily_probability : IsProbabilityMeasure (halfFamilyMeasure G root) := by
  unfold halfFamilyMeasure
  infer_instance

theorem halfFamily_eval (i : ι) :
    MeasurePreserving (fun z : ι → ℕ → V ↦ z i) (halfFamilyMeasure G root)
      (halfPathMeasure G (root i)) :=
  measurePreserving_eval _ i

theorem halfFamily_pair (i j : ι) (ne : i ≠ j) :
    MeasurePreserving (fun z : ι → ℕ → V ↦ (z i,z j)) (halfFamilyMeasure G root)
      ((halfPathMeasure G (root i)).prod (halfPathMeasure G (root j))) := by
  have independent : iIndepFun (fun (a : ι) (z : ι → ℕ → V) ↦ z a) (halfFamilyMeasure G root) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have mi := (halfFamily_eval G root i).measurable
  have mj := (halfFamily_eval G root j).measurable
  refine ⟨mi.prodMk mj, ?_⟩
  rw [← (halfFamily_eval G root i).map_eq, ← (halfFamily_eval G root j).map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map mi.aemeasurable mj.aemeasurable).mp
    (independent.indepFun ne)

/-- A finite collection of positive coordinate events has positive joint mass. -/
theorem halfFamily_rectangle_positive (S : ι → Set (ℕ → V))
    (positive : ∀ i, 0 < halfPathMeasure G (root i) (S i)) :
    0 < halfFamilyMeasure G root (Set.pi Set.univ S) := by
  rw [halfFamilyMeasure,Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (positive i).ne'))

/-- Independent extra samples can be appended to a positive joint event on
the original samples, retaining positive mass on both blocks. -/
theorem halfFamily_append_positive {κ : Type*} [Fintype κ] (extra : κ → V)
    {E : Set (ι → ℕ → V)} (positive : 0 < halfFamilyMeasure G root E)
    (S : κ → Set (ℕ → V)) (one : ∀ j, 0 < halfPathMeasure G (extra j) (S j)) :
    0 < halfFamilyMeasure G (Sum.elim root extra)
      {z | (fun i ↦ z (.inl i)) ∈ E ∧ ∀ j, z (.inr j) ∈ S j} := by
  let μ := fun i : ι ⊕ κ ↦ halfPathMeasure G (Sum.elim root extra i)
  letI (i : ι ⊕ κ) : IsProbabilityMeasure (μ i) := halfPath_probability G _
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℕ → V)
  have preserve : MeasurePreserving e (halfFamilyMeasure G (Sum.elim root extra))
      ((halfFamilyMeasure G root).prod (halfFamilyMeasure G extra)) :=
    measurePreserving_sumPiEquivProdPi μ
  have eq : {z : ι ⊕ κ → ℕ → V | (fun i ↦ z (.inl i)) ∈ E ∧ ∀ j, z (.inr j) ∈ S j} =
      e ⁻¹' (E ×ˢ Set.pi Set.univ S) := by
    ext z
    change _ ↔ (fun i : ι ↦ z (.inl i)) ∈ E ∧ (fun j : κ ↦ z (.inr j)) ∈ Set.pi Set.univ S
    simp
  rw [eq]
  rw [preserve.measure_preimage_equiv,Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero positive.ne' (halfFamily_rectangle_positive G extra S one).ne')

/-- A fixed finite set containing all common vertices of the original
traces can be covered by one extra avoiding sample per vertex. -/
theorem halfFamily_positive_no_common_vertex (A C : Finset V)
    {E : Set (ι → ℕ → V)} (positive : 0 < halfFamilyMeasure G root E)
    (safe : ∀ z ∈ E, ∀ i t, z i (t+1) ∉ A)
    (common : ∀ z ∈ E, ∀ a, (∀ i, a ∈ Set.range (z i)) → a ∈ C)
    (extra : C → V)
    (avoid : ∀ j : C, 0 < halfPathMeasure G (extra j)
      {z | (∀ t, z (t+1) ∉ A) ∧ j.val ∉ Set.range z}) :
    0 < halfFamilyMeasure G (Sum.elim root extra)
      {z | (∀ i t, z i (t+1) ∉ A) ∧ ∀ a, ∃ i, a ∉ Set.range (z i)} := by
  have pos := halfFamily_append_positive G root extra positive
    (fun j ↦ {z | (∀ t, z (t+1) ∉ A) ∧ j.val ∉ Set.range z}) avoid
  refine pos.trans_le (measure_mono ?_)
  rintro z ⟨orig,added⟩
  refine ⟨?_,?_⟩
  · intro i t
    cases i with
    | inl i => exact safe _ orig i t
    | inr j => exact (added j).1 t
  · intro a
    by_contra! visits
    have ac : a ∈ C := common _ orig a (fun i ↦ visits (.inl i))
    exact (added ⟨a,ac⟩).2 (visits (.inr ⟨a,ac⟩))

theorem halfFamily_ae_legal
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2) :
    ∀ᵐ z ∂halfFamilyMeasure G root,
      (∀ i, TransientTrace G (root i) (z i)) ∧ ∀ i j, i ≠ j → FiniteMeet (z i) (z j) := by
  have paths (i : ι) := (halfFamily_eval G root i).quasiMeasurePreserving.ae (transient (root i))
  have pairs (i j : ι) : ∀ᵐ z ∂halfFamilyMeasure G root, i ≠ j → FiniteMeet (z i) (z j) := by
    by_cases ne : i ≠ j
    · exact ((halfFamily_pair G root i j ne).quasiMeasurePreserving.ae
        (meeting (root i) (root j))).mono (fun _ h _ ↦ h)
    · exact Eventually.of_forall (fun _ h ↦ (ne h).elim)
  filter_upwards [ae_all_iff.mpr paths,ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (pairs i))]
    with z hp hm
  exact ⟨hp,hm⟩

/-- Uniform early meeting cutoff on a subevent of positive measure, for all
pairs of distinct sampled traces at once. -/
theorem halfFamily_cutoff (E : Set (ι → ℕ → V)) (positive : 0 < halfFamilyMeasure G root E)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2) :
    ∃ k : ℕ, 0 < halfFamilyMeasure G root
      {z | z ∈ E ∧ ∀ i j, i ≠ j → ∀ s t, z i s = z j t → s ≤ k ∧ t ≤ k} := by
  classical
  let pairs := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ p.1 ≠ p.2)
  have h := exists_common_meeting_cutoff (μ := halfFamilyMeasure G root) pairs
    (fun p z t ↦ z p.1 t.1 = z p.2 t.2) (fun p hp ↦
      (halfFamily_pair G root p.1 p.2 (Finset.mem_filter.mp hp).2).quasiMeasurePreserving.ae
        (meeting (root p.1) (root p.2))) positive
  obtain ⟨k,hk⟩ := h
  refine ⟨k,hk.trans_le (measure_mono ?_)⟩
  intro z hz
  exact ⟨hz.1,fun i j ne s t eq ↦ hz.2 (i,j) (by simp [pairs,ne]) (s,t) eq⟩

end Erdos64.ExpanderDegreeMoments
