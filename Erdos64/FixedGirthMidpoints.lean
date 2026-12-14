import Erdos64.FixedGirthSeparatedCore

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph HighEvenGirth
open scoped Classical

/-- At twice the case-C girth threshold, a projection of the surviving
degree-two midpoints rules out the high-midpoint branch of case B. -/
theorem few_midpoints_after_deletion (b : ℕ) (hb : 0 < b) :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    g ≤ G.girth → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ b) →
    ¬ HasPowerCycle G → (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y ≠ 2) →
    ∀ (X : Finset V) (C : PeeledCore (G.induce (↑X : Set V)ᶜ)) [Fintype C.Vertex],
    3*Fintype.card C.Vertex ≤ 2*Nat.card C.graph.edgeSet →
    2400*(∑ v ∈ X, G.degree v) ≤ 29*Fintype.card C.Vertex →
    100*(Finset.univ.filter fun v => C.graph.degree v = 2).card ≤ 49*Nat.card C.graph.edgeSet := by
  classical
  obtain ⟨g, close⟩ := fixed_girth_four_and_half b hb
  refine ⟨2*g, ?_⟩
  intro V _ G _ girth minG cap avoid sep X C _ density budget
  by_contra! many
  obtain ⟨P, dense, degrees, girthP, free⟩ :=
    dense_projection_after_deletion G minG avoid sep X C density many budget
  have positive : 0 < Nat.card P.edgeSet := by omega
  obtain ⟨e⟩ := Nat.card_pos_iff.mp positive |>.1
  haveI : Nonempty {v : C.Vertex // 3 ≤ C.graph.degree v} := by
    induction e.val using Sym2.inductionOn with
    | _ x y => exact ⟨x⟩
  apply free
  apply close P (by omega)
  · intro v
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using
      (degrees v).trans (cap _)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Set.toFinset_card] at dense
    change 5*_ < 2*P.edgeFinset.card at dense
    omega

set_option exponentiation.threshold 512 in
/-- With a half-order edge surplus after deletion, the two-core is
large enough both for the midpoint estimate and for the spectral bound. -/
theorem separated_short_cycle_after_deletion (b M : ℕ) (hb : 0 < b)
    (threshold : 2^(2^(400:ℕ)) ≤ M) :
    ∃ g n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    g ≤ G.girth → n₀ ≤ n → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ b) →
    ¬ HasPowerCycle G → (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y ≠ 2) →
    ∀ X : Finset V, X.card ≤ ⌊Real.exp ((Real.logb 2 (scale n))^8)⌋₊ →
    n + (n+1)/2 + b*X.card ≤ G.edgeFinset.card →
    ∃ t ≤ 200000*⌈1+Real.logb 2 (scale n)⌉₊,
      HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t := by
  classical
  obtain ⟨g,few⟩ := few_midpoints_after_deletion b hb
  obtain ⟨n₁,cost⟩ := eventual_midpoint_budget b b 1 (by norm_num)
  refine ⟨g,max n₁ (max (b*M) (15*(b+1))),?_⟩
  intro V _ G _ n girth large minG cap avoid sep X size room
  have big := (le_max_right ..).trans large
  have scaleSize := (le_max_right ..).trans big
  have npos : 0 < n := by clear threshold; omega
  obtain ⟨C,non,surplus,linear,order⟩ := core_after_deletion G X b ((n+1)/2) (by clear threshold; omega) cap room
  letI := C.finite_vertex
  letI : Fintype C.Vertex := Fintype.ofFinite _
  letI := non
  rw [Nat.card_eq_fintype_card] at surplus linear order
  have bound : n ≤ b*Fintype.card C.Vertex := by clear threshold; omega
  have budget := cost G X _ ((le_max_left ..).trans large) cap bound (by
    simpa only [one_mul] using (Nat.cast_le.mpr size).trans (Nat.floor_le (Real.exp_pos _).le))
  have f := few G girth minG cap avoid sep X C (by clear threshold; change Fintype.card C.Vertex ≤ n at order; omega) budget
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card] at f
  let i : C.graph ↪g G := C.inclusion.trans (SimpleGraph.Embedding.induce (G := G) (↑X : Set V)ᶜ)
  have minJ (v : C.Vertex) : 2 ≤ C.graph.degree v := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using C.minDegree v
  have maxJ (v : C.Vertex) : C.graph.degree v ≤ b := by
    have h := Fintype.card_le_of_injective _ (i.mapNeighborSet v).injective
    simp only [card_neighborSet_eq_degree] at h
    exact h.trans (cap _)
  obtain ⟨lo,hi⟩ := split_order_bounds C.graph b minJ maxJ
  have enough : M ≤ Fintype.card C.Vertex := Nat.le_of_mul_le_mul_left
    (((le_max_left ..).trans big).trans bound) hb
  obtain ⟨t,⟨v,p,cyc,len⟩,short⟩ := short_cycle_of_few_degree_two C.graph minJ f
    (threshold.trans (enough.trans (by clear threshold; omega))) (fun ⟨k,hk,x,q,hq,l⟩ =>
      avoid ⟨k,hk,i x,q.map i.toHom,hq.map i.injective,(Walk.length_map ..).trans l⟩)
  clear threshold
  have mono := hi.trans (Nat.mul_le_mul_left (b+1) order)
  have positive : (1:ℝ) ≤ Fintype.card (SplitVertex C.graph) := by
    exact_mod_cast (show 1 ≤ Fintype.card (SplitVertex C.graph) by
      have := Fintype.card_pos (α := C.Vertex); omega)
  refine ⟨t,short.le.trans ((Nat.ceil_mono ?_).trans (short_cutoff_le b n scaleSize)),?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.logb_le_logb_of_le (by norm_num) (Real.logb_pos (by norm_num) (by linarith only [positive]))
    apply Real.logb_le_logb_of_le (by norm_num) (by linarith only [positive])
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast mono) (by norm_num)
  · have eq : ((Finset.univ \ X : Finset V) : Set V) = (↑X : Set V)ᶜ := by ext; simp
    rw [eq]
    exact ⟨C.inclusion v,p.map C.inclusion.toHom,cyc.map C.inclusion.injective,(Walk.length_map ..).trans len⟩

end Erdos64.FixedOrdinaryGirth
