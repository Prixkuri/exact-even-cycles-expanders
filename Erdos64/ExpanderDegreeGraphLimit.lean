import Erdos64.ExpanderDegreeProfileLaws
import Erdos64.ExpanderRootedGraphLimit

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles MeasureTheory Filter Topology
open scoped Classical ENNReal
open private modelIso modelOf modelOf_iso from Erdos64.ExpanderDegreeBallLaws
open private edist_eq_of_iso from Erdos64.ExpanderRootedBallLaws

noncomputable def codeRepresentative (a : FiniteRootType) : FiniteRootModel := Quotient.out a

private theorem representative_cut (r : ℕ) (a b : FiniteRootType) (h : restrictCode r b = a) :
    RootedGraphIso (codeRepresentative a).2.1 (codeRepresentative a).2.2
      ((codeRepresentative b).2.1.induce (rootedBall (codeRepresentative b).2.1 (codeRepresentative b).2.2 r))
      ⟨(codeRepresentative b).2.2, by simp [rootedBall]⟩ := by
  let m := codeRepresentative b
  let S := rootedBall m.2.1 m.2.2 r
  letI := Fintype.ofFinite S
  let u : S := ⟨m.2.2, by simp [S,rootedBall]⟩
  have eq : Quotient.mk modelIso (codeRepresentative a) =
      Quotient.mk modelIso (modelOf (m.2.1.induce S) u) := by
    calc
      _ = a := Quotient.out_eq a
      _ = restrictCode r (Quotient.mk modelIso m) := h.symm.trans
        (congrArg (restrictCode r) (Quotient.out_eq b).symm)
      _ = _ := rfl
  obtain ⟨e,he⟩ : RootedGraphIso _ _ _ _ := Quotient.exact eq
  obtain ⟨f,hf⟩ := modelOf_iso (m.2.1.induce S) u
  refine ⟨f.symm.comp e, ?_⟩
  change f.symm (e _) = u
  rw [he, ← hf, RelIso.symm_apply_apply]

/-- A realization on one connected graph, with the degree finite at every vertex. -/
def RealizesDegreeProfile (x : ℕ → FiniteRootType) (U : Type) (H : SimpleGraph U) (o : U) : Prop :=
  H.Connected ∧ (∀ u, Finite (H.neighborSet u)) ∧ ∀ r,
    RootedGraphIso (codeRepresentative (x r)).2.1 (codeRepresentative (x r)).2.2
      (H.induce (rootedBall H o r)) ⟨o, by simp [rootedBall]⟩

theorem realize_degree_profile (x : ℕ → FiniteRootType)
    (compatible : ∀ r, restrictCode r (x (r+1)) = x r) :
    ∃ U H o, RealizesDegreeProfile x U H o := by
  let G (r : ℕ) := (codeRepresentative (x r)).2.1
  let o (r : ℕ) := (codeRepresentative (x r)).2.2
  choose e he using fun r ↦ representative_cut r _ _ (compatible r)
  let step (r : ℕ) := (Embedding.induce (rootedBall (G (r+1)) (o (r+1)) r)).comp (e r).toEmbedding
  have within (r : ℕ) (v : Fin (codeRepresentative (x r)).1) :
      (G r).edist (o r) v ≤ (r : ENat) := by
    rw [← edist_eq_of_iso (e r), he r, rootedBall_edist]
    exact (e r v).property
  obtain ⟨U,H,z,conn,balls⟩ := exists_graph_of_rootedBall_chain G o step
    (fun r ↦ congrArg Subtype.val (he r)) (fun r v ↦ by
      change (G (r+1)).edist (o (r+1)) (e r v).val = _
      rw [← rootedBall_edist (G (r+1)) (o (r+1)) r (e r v), ← he r, edist_eq_of_iso])
    within (fun r v near ↦ by
      obtain ⟨u,eq⟩ := (e r).toEquiv.surjective ⟨v,near⟩
      exact ⟨u,congrArg Subtype.val eq⟩)
  refine ⟨U,H,z,conn,?_,balls⟩
  intro v
  obtain ⟨p⟩ := conn z v
  obtain ⟨iso,_⟩ := balls (p.length+1)
  letI := Finite.of_equiv _ iso.toEquiv
  have near (w : H.neighborSet v) : (w : U) ∈ rootedBall H z (p.length+1) := by
    change H.edist z w ≤ ((p.length+1 : ℕ) : ENat)
    simpa [edist_eq_one_iff_adj.mpr w.property] using
      (H.edist_triangle (u := z) (v := v) (w := w)).trans
        (add_le_add_right p.edist_le (H.edist v w))
  exact Finite.of_injective (fun w : H.neighborSet v ↦ (⟨w.val, near w⟩ : rootedBall H z (p.length+1)))
    (fun _ _ eq ↦ Subtype.ext (congrArg (fun w : rootedBall H z (p.length+1) ↦ w.val) eq))

theorem DegreeBallLaw.ae_realized (L : DegreeBallLaw) :
    ∀ᵐ x ∂L.profileMeasure, ∃ U H o, RealizesDegreeProfile x U H o :=
  L.profile_ae_compatible.mono realize_degree_profile

theorem DegreeBallLaw.ae_positive_coordinates (L : DegreeBallLaw) :
    ∀ᵐ x ∂L.profileMeasure, ∀ r, 0 < L.prob r (x r) := by
  apply ae_all_iff.mpr
  intro r
  let f (a : FiniteRootType) : ℝ≥0∞ := if 0 < L.prob r a then 0 else 1
  have zero : ∫⁻ x, f (x r) ∂L.profileMeasure = 0 := by
    rw [L.profile_coordinate_integral, lintegral_countable']
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_cases h : 0 < L.prob r a
    · simp [f,h]
    · have hz := le_antisymm (le_of_not_gt h) (L.nonneg r a)
      change f a * ENNReal.ofReal (L.prob r a) = 0
      simp [hz]
  have ae := (lintegral_eq_zero_iff ((measurable_of_countable f).comp (measurable_pi_apply r))).mp zero
  filter_upwards [ae] with x hx
  by_contra h
  simpa [Function.comp_def,f,h] using hx

/-- A common subsequence has limiting stationary ball masses. Almost every profile
has a locally finite graph realization and occurs at every fixed radius throughout
the tail of that same subsequence. -/
theorem exists_degree_graph_limit {α A : ℝ} (ha : 0 < α) {n : ℕ → ℕ}
    [∀ i, Nonempty (Fin (n i))] (G : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (G i).degree v)
    (mom : ∀ i, (∑ v, ((G i).degree v : ℝ)^(1+α)) ≤ A*n i) :
    ∃ (k : ℕ → ℕ) (L : DegreeBallLaw), StrictMono k ∧
      (∀ r a, Tendsto (fun i ↦ ballMass (G (k i)) r a) atTop (𝓝 (L.prob r a))) ∧
      ∀ᵐ x ∂L.profileMeasure, (∃ U H o, RealizesDegreeProfile x U H o) ∧
        ∀ r, ∀ᶠ i in atTop, ∃ v, ballCode (G (k i)) v r = x r := by
  obtain ⟨k,hk,p,nn,total,lim,compat⟩ := exists_compatible_degree_ball_laws ha G mind mom
  let L : DegreeBallLaw := ⟨p,nn,total,compat⟩
  refine ⟨k,L,hk,lim,?_⟩
  filter_upwards [L.ae_realized,L.ae_positive_coordinates] with x graph pos
  exact ⟨graph,fun r ↦ eventually_realized (fun i ↦ G (k i)) (pos r) (lim r _)⟩

end Erdos64.ExpanderDegreeMoments
