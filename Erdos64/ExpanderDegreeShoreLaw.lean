import Erdos64.ExpanderDegreeFamilyLaw

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph MeasureTheory ExpanderExactCycles
open scoped Classical ENNReal
open private finite_rootedBall edist_le_add_one_of_adj from Erdos64.ExpanderEscapeArcs

variable {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)] in
private theorem trace_distance {u : V} {z : ℕ → V} (legal : TransientTrace G u z) (n : ℕ) :
    G.edist u (z n) ≤ (n : ENat) := by
  induction n with
  | zero => simp [legal.1]
  | succ n ih =>
    rw [Nat.cast_succ]
    rcases legal.2.1 n with eq | edge
    · rw [← eq]
      exact ih.trans (le_add_of_nonneg_right (by simp))
    · exact (edist_le_add_one_of_adj edge).trans (add_le_add_right ih _)

/-- On a two-vertex shore, the finite family of independent samples that
avoids the shore and defeats every singleton cut can be chosen with
positive joint probability. -/
theorem exists_positive_two_shore_family [DecidableEq V] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    ∃ (ι : Type) (_ : Fintype ι) (root : ι → V), (∀ i, root i = x ∨ root i = y) ∧
      0 < halfFamilyMeasure G root {z | (∀ i t, z i (t+1) ∉ insert x (insert y B)) ∧
          ∀ a, ∃ i, a ∉ Set.range (z i)} := by
  classical
  let A := insert x (insert y B)
  let seed (i : Bool) := if i then y else x
  let avoid : Set (ℕ → V) := {z | ∀ i, z (i+1) ∉ A}
  obtain ⟨u,hu,fu,left⟩ := shore.infinite_external_reach noShore {y} (by simp)
  obtain ⟨v,hv,fv,right⟩ := shore.infinite_external_reach noShore {x} (by simp)
  have ux := hu.resolve_right (by simpa using fu)
  have vy := hv.resolve_left (by simpa using fv)
  subst u
  subst v
  have px : 0 < halfPathMeasure G x avoid := escape _ _ (by simpa [A,Finset.union_comm] using left)
  have py : 0 < halfPathMeasure G y avoid :=
    escape _ _ (by simpa [A,Finset.union_comm,Finset.insert_comm x y] using right)
  have initial := halfFamily_rectangle_positive G seed (fun _ ↦ avoid) (by
    intro i
    cases i
    · exact px
    · exact py)
  obtain ⟨k,hk⟩ := halfFamily_cutoff G seed (Set.pi Set.univ (fun _ ↦ avoid)) initial meeting
  let C := (finite_rootedBall G x k).toFinset
  let E : Set (Bool → ℕ → V) := {z | (∀ i t, z i (t+1) ∉ A) ∧
    ∀ a, (∀ i, a ∈ Set.range (z i)) → a ∈ C}
  have ep : 0 < halfFamilyMeasure G seed E := by
    apply hk.trans_le
    apply measure_mono_ae
    filter_upwards [halfFamily_ae_legal G seed transient meeting] with z law hz
    refine ⟨fun i t ↦ hz.1 i (Set.mem_univ i) t,?_⟩
    intro a common
    obtain ⟨s,hs⟩ := common false
    obtain ⟨t,ht⟩ := common true
    have small := (hz.2 false true (by decide) s t (hs.trans ht.symm)).1
    have near := (trace_distance G (law.1 false) s).trans (show (s : ENat) ≤ (k : ENat) by exact_mod_cast small)
    change G.edist x (z false s) ≤ (k : ENat) at near
    simpa [C,rootedBall,← hs] using near
  have add (j : C) : ∃ r, (r = x ∨ r = y) ∧ 0 < halfPathMeasure G r
      {z | (∀ t, z (t+1) ∉ A) ∧ j.val ∉ Set.range z} := by
    obtain ⟨r,roots,off,many⟩ := shore.infinite_external_reach noShore {j.val} (by simp)
    refine ⟨r,roots,(escape _ _ many).trans_le ?_⟩
    apply measure_mono_ae
    filter_upwards [transient r] with z valid hz
    refine ⟨?_,?_⟩
    · intro t mem
      apply hz t
      simp only [A,Finset.mem_insert] at mem
      simp only [Finset.mem_insert,Finset.mem_union]
      tauto
    · rintro ⟨i,hi⟩
      cases i with
      | zero => exact off (by simpa [valid.1] using hi)
      | succ i => exact hz i (by simp [hi])
  choose extra roots ex using add
  refine ⟨Bool ⊕ C,inferInstance,Sum.elim seed extra,?_,?_⟩
  · intro i
    cases i with
    | inl i => cases i <;> simp [seed]
    | inr j => exact roots j
  exact halfFamily_positive_no_common_vertex G seed A C ep (fun _ hz ↦ hz.1)
    (fun _ hz ↦ hz.2) extra ex

open Filter in
theorem halfFamily_positive_uniform_last_visit {ι : Type*} [Fintype ι] (root : ι → V)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (F : Finset V) {E : Set (ι → ℕ → V)} (positive : 0 < halfFamilyMeasure G root E) :
    ∃ L : ℕ, 0 < halfFamilyMeasure G root
      {z | z ∈ E ∧ ∀ i t, L < t → z i t ∉ F} := by
  classical
  have each (i : ι) := (halfFamily_eval G root i).quasiMeasurePreserving.ae (transient (root i))
  let S (k : ℕ) : Set (ι → ℕ → V) := {z | z ∈ E ∧ ∀ i t, k < t → z i t ∉ F}
  have covered : ∀ᵐ z ∂halfFamilyMeasure G root, z ∈ E → z ∈ ⋃ k, S k := by
    filter_upwards [ae_all_iff.mpr each] with z valid hz
    choose k hk using (fun i ↦ (valid i).2.2 F)
    refine Set.mem_iUnion.mpr ⟨Finset.univ.sup k,hz,?_⟩
    exact fun i t ht ↦ hk i t ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans_lt ht)
  by_contra none
  have zero : halfFamilyMeasure G root (⋃ k, S k) = 0 :=
    measure_iUnion_null (fun k ↦ le_antisymm (le_of_not_gt (fun h ↦ none ⟨k,h⟩)) bot_le)
  exact positive.not_ge (zero ▸ measure_mono_ae covered)

end Erdos64.ExpanderDegreeMoments
