import Erdos64.ExpanderDegreeBallTails

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph Finset Filter Topology ExpanderExactCycles
open scoped Classical

abbrev FiniteRootModel := Σ n : ℕ, SimpleGraph (Fin n) × Fin n

private def modelIso : Setoid FiniteRootModel where
  r a b := RootedGraphIso a.2.1 a.2.2 b.2.1 b.2.2
  iseqv := ⟨fun _ ↦ ⟨Iso.refl,rfl⟩,
    fun ⟨e,h⟩ ↦ ⟨e.symm,by rw [← h]; exact RelIso.symm_apply_apply e _⟩,
    fun ⟨e,h⟩ ⟨g,k⟩ ↦ ⟨g.comp e,by change g (e _) = _; rw [h,k]⟩⟩

def FiniteRootType := Quotient modelIso
instance : Countable FiniteRootType := inferInstanceAs (Countable (Quotient modelIso))

private noncomputable def modelOf {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) : FiniteRootModel :=
  let e := Fintype.equivFin V
  ⟨Fintype.card V,G.comap e.symm,e o⟩

private theorem modelOf_iso {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) :
    RootedGraphIso G o (modelOf G o).2.1 (modelOf G o).2.2 :=
  ⟨(Iso.comap (Fintype.equivFin V).symm G).symm,rfl⟩

noncomputable def ballCode {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (r : ℕ) : FiniteRootType :=
  letI := Fintype.ofFinite (rootedBall G o r)
  Quotient.mk modelIso (modelOf (G.induce (rootedBall G o r)) ⟨o,by simp [rootedBall]⟩)

private def boundedCode {K} (m : RootedGraphModel K) : FiniteRootType :=
  Quotient.mk modelIso ⟨m.1.val,m.2⟩

private theorem code_of_model {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (r K : ℕ)
    (m : RootedGraphModel K) (iso : RootedGraphIso (G.induce (rootedBall G o r)) ⟨o,by simp [rootedBall]⟩
      m.2.1 m.2.2) : ballCode G o r = boundedCode m := by
  letI := Fintype.ofFinite (rootedBall G o r)
  obtain ⟨e,he⟩ := modelOf_iso (G.induce (rootedBall G o r)) (⟨o,by simp [rootedBall]⟩ : rootedBall G o r)
  obtain ⟨g,hg⟩ := iso
  apply Quotient.sound
  exact ⟨g.comp e.symm,by change g (e.symm _) = _; rw [← he,RelIso.symm_apply_apply,hg]⟩

noncomputable def ballMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (a : FiniteRootType) : ℝ :=
  ∑ o,if ballCode G o r = a then degreeMass G o else 0

theorem mass_codes {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (F : Finset FiniteRootType) :
    ∑ a ∈ F,ballMass G r a = ∑ x,if ballCode G x r ∈ F then degreeMass G x else 0 := by
  unfold ballMass
  rw [sum_comm]
  simp [sum_ite_eq]

theorem tight_codes {α A : ℝ} (ha : 0 < α) (r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset FiniteRootType,∀ (n : ℕ) [Nonempty (Fin n)] (G : SimpleGraph (Fin n)),
      (∀ x,3 ≤ G.degree x) → (∑ x,(G.degree x : ℝ)^(1+α) ≤ A*n) →
      1-ε ≤ ∑ a ∈ F,ballMass G r a := by
  obtain ⟨K,models⟩ := uniform_finite_ball_models (A := A) ha r ε he
  let F := (univ : Finset (RootedGraphModel K)).image boundedCode
  refine ⟨F,?_⟩
  intro n _ G mind moment
  obtain ⟨E,small,cover⟩ := models n G mind moment
  have vp : 0 < volume G := sum_pos (fun x _ ↦ by exact_mod_cast (show 0 < G.degree x by have := mind x; omega)) univ_nonempty
  have nn (x) : 0 ≤ degreeMass G x := div_nonneg (Nat.cast_nonneg _) vp.le
  have point (x) : degreeMass G x ≤ (if x ∈ E then degreeMass G x else 0) +
      (if ballCode G x r ∈ F then degreeMass G x else 0) := by
    by_cases hx : x ∈ E
    · split_ifs <;> linarith [nn x]
    · obtain ⟨m,hm⟩ := cover x hx
      have mem : ballCode G x r ∈ F := mem_image.mpr ⟨m,mem_univ _,(code_of_model G x r K m hm).symm⟩
      simp [hx,mem]
  have b := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ ↦ point x)
  rw [degreeMass_sum G vp,sum_add_distrib,← mass_codes,← sum_filter] at b
  have eq : univ.filter (fun x ↦ x ∈ E) = E := by ext; simp
  rw [eq] at b
  change (∑ x ∈ E,degreeMass G x) ≤ ε at small
  linarith

/-- Countable-coordinate compactness and uniform tightness give probability
marginals, with no loss of mass to larger and larger finite types. -/
theorem exists_degree_ball_subsequence {α A : ℝ} (ha : 0 < α) {n : ℕ → ℕ}
    [∀ i,Nonempty (Fin (n i))] (G : ∀ i,SimpleGraph (Fin (n i)))
    (mind : ∀ i x,3 ≤ (G i).degree x)
    (mom : ∀ i,(∑ x,((G i).degree x : ℝ)^(1+α)) ≤ A*n i) :
    ∃ f : ℕ → ℕ,StrictMono f ∧ ∃ p : ℕ → FiniteRootType → ℝ,
      (∀ r a,0 ≤ p r a) ∧ (∀ r,HasSum (p r) 1) ∧
      ∀ r a,Tendsto (fun i ↦ ballMass (G (f i)) r a) atTop (𝓝 (p r a)) := by
  let X := ℕ → FiniteRootType → Set.Icc (0:ℝ) 1
  letI : CompactSpace X := inferInstanceAs (CompactSpace (ℕ → FiniteRootType → Set.Icc (0:ℝ) 1))
  letI : FirstCountableTopology X := inferInstanceAs (FirstCountableTopology (ℕ → FiniteRootType → Set.Icc (0:ℝ) 1))
  have nn i x : 0 ≤ degreeMass (G i) x := by unfold degreeMass volume; positivity
  have finiteBound (i r) (F : Finset FiniteRootType) : (∑ a ∈ F,ballMass (G i) r a) ≤ 1 := by
    rw [mass_codes,← degreeMass_sum (G i) (sum_pos (fun x _ ↦ by
      exact_mod_cast (show 0 < (G i).degree x by have := mind i x; omega)) univ_nonempty)]
    exact sum_le_sum fun x _ ↦ by split_ifs <;> first | rfl | exact nn i x
  let laws (i : ℕ) : X := fun r a ↦ ⟨ballMass (G i) r a,sum_nonneg (fun x _ ↦ by split_ifs <;> first | exact nn i x | exact le_rfl),
    by simpa using finiteBound i r {a}⟩
  obtain ⟨p,f,mono,converges⟩ := SeqCompactSpace.tendsto_subseq laws
  have coord r a : Tendsto (fun i ↦ ballMass (G (f i)) r a) atTop (𝓝 (p r a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp converges r) a)
  refine ⟨f,mono,fun r a ↦ p r a,fun r a ↦ (p r a).property.1,?_,coord⟩
  intro r
  have sums (F : Finset FiniteRootType) := tendsto_finset_sum F (fun a _ ↦ coord r a)
  have upper (F : Finset FiniteRootType) : (∑ a ∈ F,(p r a : ℝ)) ≤ 1 :=
    le_of_tendsto (sums F) (Eventually.of_forall fun i ↦ finiteBound (f i) r F)
  have summ := summable_of_sum_le (fun a ↦ (p r a).property.1) upper
  have total : (∑' a,(p r a : ℝ)) = 1 := by
    apply le_antisymm (summ.tsum_le_of_sum_le upper)
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨F,high⟩ := tight_codes (A := A) ha r ε he
    have lower : 1-ε ≤ ∑ a ∈ F,(p r a : ℝ) := ge_of_tendsto (sums F)
      (Eventually.of_forall fun i ↦ high _ (G (f i)) (mind _) (mom _))
    have sub := summ.sum_le_tsum F (fun a _ ↦ (p r a).property.1)
    linarith
  simpa only [total] using summ.hasSum

end Erdos64.ExpanderDegreeMoments


