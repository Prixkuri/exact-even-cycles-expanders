import Erdos64.ExpanderDegreeGraphLimit
import Erdos64.ExpanderRandomRootedLimit

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles MeasureTheory Filter Topology
open scoped Classical
open private modelIso modelOf modelOf_iso from Erdos64.ExpanderDegreeBallLaws
open private restrict_ball_match degree_eq_of_rootedBallIso from Erdos64.ExpanderRandomRootedLimit

private theorem code_ball_iso {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (r : ℕ) {a : FiniteRootType} (h : ballCode G o r = a) :
    RootedGraphIso (G.induce (rootedBall G o r)) ⟨o,by simp [rootedBall]⟩
      (codeRepresentative a).2.1 (codeRepresentative a).2.2 := by
  letI := Fintype.ofFinite (rootedBall G o r)
  let u : rootedBall G o r := ⟨o, by simp [rootedBall]⟩
  have eq : Quotient.mk modelIso (modelOf (G.induce (rootedBall G o r)) u) =
      Quotient.mk modelIso (codeRepresentative a) := h.trans (Quotient.out_eq a).symm
  obtain ⟨e,he⟩ := modelOf_iso (G.induce (rootedBall G o r)) u
  obtain ⟨f,hf⟩ : RootedGraphIso _ _ _ _ := Quotient.exact eq
  exact ⟨f.comp e, by change f (e u) = _; rw [he,hf]⟩

theorem RealizesDegreeProfile.local_approximation {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (G : ∀ i, SimpleGraph (Fin (n i))) {x : ℕ → FiniteRootType} {U H o}
    (graph : RealizesDegreeProfile x U H o)
    (occurs : ∀ r, ∀ᶠ i in atTop, ∃ v, ballCode (G i) v r = x r) :
    ∃ root, RootedLocallyConverges H o G root := by
  classical
  let fits (i r : ℕ) := ∃ v : Fin (n i), RootedGraphIso (H.induce (rootedBall H o r))
    ⟨o,by simp [rootedBall]⟩ ((G i).induce (rootedBall (G i) v r)) ⟨v,by simp [rootedBall]⟩
  have eventual (r : ℕ) : ∀ᶠ i in atTop, fits i r := by
    filter_upwards [occurs r] with i hi
    obtain ⟨v,hv⟩ := hi
    obtain ⟨e,he⟩ := graph.2.2 r
    obtain ⟨f,hf⟩ := code_ball_iso (G i) v r hv
    refine ⟨v,f.symm.comp e.symm, ?_⟩
    change f.symm (e.symm _) = _
    rw [← he,RelIso.symm_apply_apply,← hf,RelIso.symm_apply_apply]
  let radius (i : ℕ) := Nat.findGreatest (fits i) i
  let root (i : ℕ) := if h : fits i (radius i) then Classical.choose h else Classical.arbitrary _
  refine ⟨root, fun r ↦ ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual r)
  refine ⟨max N r,fun i hi ↦ ?_⟩
  have hit := hN i ((le_max_left _ _).trans hi)
  have le := (le_max_right N r).trans hi
  have good : fits i (radius i) := Nat.findGreatest_spec le hit
  obtain ⟨e,he⟩ := restrict_ball_match _ _ _ _ (Nat.le_findGreatest le hit) (Classical.choose_spec good)
  rw [show root i = Classical.choose good from dif_pos good]
  exact ⟨e,congrArg Subtype.val he⟩

theorem exists_degree_structural_limit {α A : ℝ} (ha : 0 < α) {n : ℕ → ℕ}
    [∀ i, Nonempty (Fin (n i))] (G : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (G i).degree v)
    (mom : ∀ i, (∑ v, ((G i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (G i).Connected)
    (deleted : ∀ i v, ((G i).induce ({v}ᶜ : Set (Fin (n i)))).Connected) :
    ∃ (k : ℕ → ℕ) (L : DegreeBallLaw), StrictMono k ∧
      (∀ r a, Tendsto (fun i ↦ ballMass (G (k i)) r a) atTop (𝓝 (L.prob r a))) ∧
      ∀ᵐ x ∂L.profileMeasure, ∃ U H o, RealizesDegreeProfile x U H o ∧ Infinite U ∧
        NoFiniteShore H 1 ∧ (∀ v, 3 ≤ Nat.card (H.neighborSet v)) ∧
        ∃ root, RootedLocallyConverges H o (fun i ↦ G (k i)) root := by
  classical
  obtain ⟨k,L,hk,lim,ae⟩ := exists_degree_graph_limit ha G mind mom
  refine ⟨k,L,hk,lim,?_⟩
  filter_upwards [ae] with x hx
  obtain ⟨⟨U,H,o,graph⟩,occurs⟩ := hx
  obtain ⟨root,loc⟩ := graph.local_approximation (fun i ↦ G (k i)) occurs
  have growth : Tendsto (fun i ↦ Fintype.card (Fin (n (k i)))) atTop atTop := by
    simpa using orders.comp hk.tendsto_atTop
  have shore := loc.noFiniteShore_one _ _ root graph.1 growth (fun i ↦ conn (k i)) (fun i ↦ deleted (k i))
  refine ⟨U,H,o,graph,?_,shore,?_,root,loc⟩
  · by_contra! finite
    letI := Fintype.ofFinite U
    obtain ⟨_,_,y,hy,_,_⟩ := shore ∅ Finset.univ (by simp) (by simp) ⟨o,Finset.mem_univ _⟩
    exact hy (Finset.mem_univ y)
  · letI (v : U) : Finite (H.neighborSet v) := graph.2.1 v
    letI (v : U) : Fintype (H.neighborSet v) := Fintype.ofFinite _
    intro v
    obtain ⟨p⟩ := graph.1 o v
    obtain ⟨N,matchBall⟩ := loc (p.length+1)
    obtain ⟨e,he⟩ := matchBall N le_rfl
    let u : rootedBall H o (p.length+1) := ⟨v,p.edist_le.trans (by exact_mod_cast Nat.le_succ p.length)⟩
    have eq : H.degree v = (G (k N)).degree (e u) := degree_eq_of_rootedBallIso e he u p.edist_le
    rw [Nat.card_eq_fintype_card,H.card_neighborSet_eq_degree,eq]
    exact mind _ _

end Erdos64.ExpanderDegreeMoments

