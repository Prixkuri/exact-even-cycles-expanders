import Erdos64.ExpanderDegreePortTransfer

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
open private code_ball_iso from Erdos64.ExpanderDegreeStructuralLimit

/-- A code qualifies at horizon k if its chart extends to a graph realizing
the bounded escape increments. Transfer then works in every finite graph
having this code at the indicated radius. -/
def HalfPortCode (B : ℕ) (S : Finset ℕ) (k : ℕ) (a : FiniteRootType) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (o : V),
    RootedGraphIso (codeRepresentative a).2.1 (codeRepresentative a).2.2
      (G.induce (rootedBall G o (B+B+k))) ⟨o,by simp [rootedBall]⟩ ∧
    ∃ inst : ∀ v, Fintype (G.neighborSet v), letI := inst
      ∀ s ∈ S, 0 < s ∧ HalfWindowIncrement G o B s k

theorem halfPortCode_transfer {V : Type} [Fintype V] (G : SimpleGraph V) (o : V)
    {B k : ℕ} {S : Finset ℕ} (code : HalfPortCode B S k (ballCode G o (B+B+k))) :
    ∀ s ∈ S, 0 < s ∧ HalfWindowIncrement G o B s k := by
  classical
  obtain ⟨U,H,p,⟨e,he⟩,lf,all⟩ := code
  letI := lf
  obtain ⟨f,hf⟩ := code_ball_iso G o (B+B+k) rfl
  intro s hs
  refine ⟨(all s hs).1,(all s hs).2.transfer (f.symm.comp e.symm) ?_⟩
  change (f.symm (e.symm _) : V) = o
  rw [← he,RelIso.symm_apply_apply,← hf,RelIso.symm_apply_apply]

def HalfPortCylinder (B : ℕ) (S : Finset ℕ) : Set (ℕ → FiniteRootType) :=
  {x | ∀ k, HalfPortCode B S k (x (B+B+k))}

theorem exists_positive_halfPortCylinder (L : DegreeBallLaw) {E : Set (ℕ → FiniteRootType)}
    (positive : 0 < L.profileMeasure E)
    (arcs : ∀ᵐ x ∂L.profileMeasure, x ∈ E →
      ∃ V G o, RealizesDegreeProfile x V G o ∧
        ∃ inst : ∀ v, Fintype (G.neighborSet v), letI := inst
          HasHalfEscapeArcs G) :
    ∃ S : Finset ℕ, ∃ B : ℕ, S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧
      0 < L.profileMeasure (HalfPortCylinder B S) := by
  classical
  let C (p : Finset ℕ × ℕ) : Set (ℕ → FiniteRootType) :=
    {x | p.1.Nonempty ∧ (p.1.gcd id = 1 ∨ p.1.gcd id = 2) ∧ x ∈ HalfPortCylinder p.2 p.1}
  have cover : ∀ᵐ x ∂L.profileMeasure, x ∈ E → x ∈ ⋃ p, C p := by
    filter_upwards [arcs] with x hx he
    obtain ⟨V,G,o,graph,inst,ports⟩ := hx he
    letI := inst
    obtain ⟨S,B,ne,gcd,bound⟩ := ports.exists_uniform_bounds graph.1 o
    exact Set.mem_iUnion.mpr ⟨(S,B),ne,gcd,fun k ↦
      ⟨V,G,o,graph.2.2 _,inst,fun s hs ↦ ⟨(bound s hs).1,(bound s hs).2 k⟩⟩⟩
  have unionPos := positive.trans_le (measure_mono_ae cover)
  obtain ⟨⟨S,B⟩,pos⟩ : ∃ p, 0 < L.profileMeasure (C p) := by
    by_contra! no
    exact unionPos.ne' (measure_iUnion_null fun p ↦ le_antisymm (no p) (zero_le _))
  have h : S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) := by
    by_contra bad
    have zero : C (S,B) = ∅ := by
      ext x
      constructor
      · exact fun hx ↦ (bad ⟨hx.1,hx.2.1⟩).elim
      · exact fun hx ↦ hx.elim
    simp [zero] at pos
  exact ⟨S,B,h.1,h.2,pos.trans_le (measure_mono fun _ hx ↦ hx.2.2)⟩

/-- The qualifying roots have one strictly positive stationary-mass bound
valid for every fixed horizon, eventually along the same graph sequence. -/
theorem halfPortCylinder_finite_density {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (L : DegreeBallLaw) (lim : ∀ r a, Tendsto (fun i ↦ ballMass (G i) r a) atTop (𝓝 (L.prob r a)))
    (mind : ∀ i u, 3 ≤ (G i).degree u) [∀ i, Nonempty (Fin (n i))]
    {B : ℕ} {S : Finset ℕ} (pos : 0 < L.profileMeasure (HalfPortCylinder B S)) :
    ∃ δ > 0, ∀ k, ∀ᶠ i in atTop,
      δ ≤ ∑ w ∈ univ.filter (fun w ↦ ∀ s ∈ S, 0 < s ∧ HalfWindowIncrement (G i) w B s k),
        degreeMass (G i) w := by
  classical
  let μ := L.profileMeasure
  let C := HalfPortCylinder B S
  let δ := (μ C).toReal / 2
  have posReal := ENNReal.toReal_pos pos.ne' (measure_ne_top μ C)
  refine ⟨δ,half_pos posReal,fun k ↦ ?_⟩
  let r := B+B+k
  let P (a : FiniteRootType) := HalfPortCode B S k a
  let D : Set FiniteRootType := {a | P a}
  have sub : C ⊆ {x | x r ∈ D} := fun _ hx ↦ hx k
  have bound := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono sub)
  change (μ C).toReal ≤ (L.profileMeasure {x | x r ∈ D}).toReal at bound
  rw [L.coordinate_event] at bound
  let q (a : FiniteRootType) := if a ∈ D then L.prob r a else 0
  have nn a : 0 ≤ q a := by dsimp [q]; split <;> first | exact L.nonneg _ _ | rfl
  have le a : q a ≤ L.prob r a := by dsimp [q]; split <;> first | rfl | exact L.nonneg _ _
  have sum := Summable.of_nonneg_of_le nn le (L.total r).summable
  change (μ C).toReal ≤ (ENNReal.ofReal (∑' a,q a)).toReal at bound
  rw [ENNReal.toReal_ofReal (tsum_nonneg nn)] at bound
  obtain ⟨F,hF⟩ := (sum.hasSum.eventually_const_lt ((half_lt_self posReal).trans_le bound)).exists
  let A := F.filter P
  have big : δ < ∑ a ∈ A,L.prob r a := by
    rw [sum_filter]
    exact hF
  filter_upwards [(tendsto_finset_sum A (fun a _ ↦ lim r a)).eventually_const_lt big] with i hi
  rw [mass_codes,← sum_filter] at hi
  apply hi.le.trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,halfPortCode_transfer (G i) w (mem_filter.mp (mem_filter.mp hw).2).2⟩
  · intro w _ _
    have vp : 0 < volume (G i) := sum_pos
      (fun v _ ↦ by exact_mod_cast (show 0 < (G i).degree v by have := mind i v; omega)) univ_nonempty
    exact div_nonneg (Nat.cast_nonneg _) vp.le

end Erdos64.ExpanderDegreeMoments
