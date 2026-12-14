import Erdos64.FixedGirthSubcubic

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- Shifting every unmarked position by one gives an injection into the
marked positions, including across the closing edge of the walk. -/
theorem degree_marks_of_separation {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : ∀ x, 2 ≤ G.degree x)
    (sep : ∀ x y, G.Adj x y → G.degree x = 2 → G.degree y ≠ 2)
    {v : V} (p : G.Walk v v) [NeZero p.length] :
    ∃ B : Finset (ZMod p.length), (∀ x ∈ B, 3 ≤ G.degree (p.getVert x.val)) ∧
      49*p.length ≤ 100*B.card ∧ ∀ x : ZMod p.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B := by
  classical
  let f (x : ZMod p.length) := p.getVert x.val
  let B := Finset.univ.filter (fun x => 3 ≤ G.degree (f x))
  have mem (x) : x ∈ B ↔ 3 ≤ G.degree (f x) := by simp [B]
  have next (x) (miss : x ∉ B) : x+1 ∈ B := by
    have deg := minimum (f x)
    have low := mt (mem x).mpr miss
    have val : (x+1).val = (x.val+1)%p.length := by
      rw [← Nat.cast_one (R := ZMod p.length),← ZMod.natCast_zmod_val x,← Nat.cast_add,ZMod.val_natCast]
      simp
    have adj : G.Adj (f x) (f (x+1)) := by
      dsimp [f]; rw [val]
      have h := p.adj_getVert_succ (ZMod.val_lt x)
      by_cases lt : x.val+1 < p.length
      · rwa [Nat.mod_eq_of_lt lt]
      · have last : x.val+1 = p.length := by have := ZMod.val_lt x; omega
        simpa [last] using h
    have ne := sep _ _ adj (by omega)
    have hi := minimum (f (x+1))
    exact (mem _).mpr (by omega)
  have sub : Bᶜ.image (fun x => x+1) ⊆ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact next x (Finset.mem_compl.mp hx)
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ eq => add_right_cancel eq),
    Finset.card_compl,ZMod.card] at count
  exact ⟨B,fun x hx => (mem x).mp hx,by omega,fun x => by
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr (Or.inl (next x h))⟩

/-- The end of cases B and C after density extraction. The short-cycle
premise is tested only on the induced graph, assuming no power cycle. -/
theorem power_cycle_from_separated_core (b : ℕ) (hb : 0 < b) :
    ∃ g n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (c : ℝ), H.Nonempty → g ≤ G.girth →
    n₀ ≤ H.card → (∀ x, G.degree x ≤ b) → 3/2 < c →
    (∀ S ⊆ H, c*S.card ≤ ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) →
    (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S ⊆ H, S.Nonempty → S.card ≤ ⌈Real.exp ((Real.logb 2 (scale H.card))^8)⌉₊ →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card < ((outsideNeighbors G H S).card : ℝ)*b) →
    let J := G.induce (H : Set V)
    (¬ HasPowerCycle J → ∀ X : Finset ↥H, X.card ≤ ⌊Real.exp ((Real.logb 2 (scale H.card))^8)⌋₊ →
      ∃ t ≤ 200000*⌈1+Real.logb 2 (scale H.card)⌉₊,
        HasCycleLength (J.induce ((Finset.univ \ X : Finset ↥H) : Set ↥H)) t) → HasPowerCycle G := by
  classical
  obtain ⟨g,n,network⟩ := fixed_girth_expander_power_cycle b 200000 hb
  refine ⟨g,n,?_⟩
  intro V _ _ G _ H c non girth order cap high inc globalExp localExp J short
  letI : Nonempty ↥(H : Set V) := ⟨⟨non.choose,non.choose_spec⟩⟩
  let e := Embedding.induce (G := G) (H : Set V)
  suffices HasPowerCycle J by
    obtain ⟨k,hk,x,p,cyc,len⟩ := this
    exact ⟨k,hk,e x,p.map e.toHom,cyc.map e.injective,(Walk.length_map ..).trans len⟩
  by_contra avoid
  have incidence := induced_incidence_bound G H (fun S h => le_trans
    (mul_le_mul_of_nonneg_right (by linarith : (149/100:ℝ) ≤ c) (Nat.cast_nonneg _)) (inc S h))
  have degrees (v : ↥H) : 2 ≤ J.degree v ∧ J.degree v ≤ b := by
    have lower := incidence {v}
    have sum := local_degree_sum J {v}
    simp only [Finset.card_singleton,Finset.sum_singleton] at lower sum
    change 149*1+100*(insideEdges J (Finset.univ \ {v})).card ≤ 100*J.edgeFinset.card at lower
    have upper := Fintype.card_le_of_injective _ (e.mapNeighborSet v).injective
    simp only [card_neighborSet_eq_degree] at upper
    exact ⟨by omega,upper.trans (cap _)⟩
  obtain ⟨x,p,hp,len⟩ := J.exists_girth_eq_length.mpr
    (HighEvenGirth.not_acyclic_of_min_two (fun x => (degrees x).1))
  have mapped := G.girth_le_length (hp.map e.injective (f := e.toHom))
  have gJ : g ≤ J.girth := girth.trans (by simpa [len] using mapped)
  apply avoid
  apply network J gJ (by simpa using order) degrees _ _ (by simpa using short avoid)
  · intro u p _ _ _
    exact degree_marks_of_separation J (fun x => (degrees x).1) (separated_of_incidence G H c high inc) p
  all_goals intro S nonS bound
  all_goals
    let U := S.image Subtype.val
    have sub : U ⊆ H := fun x hx => by obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx; exact v.property
    have count : U.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have outer := induced_outer_count_in_domain G H S
    have cmp : ((outsideNeighbors G H U).card : ℝ)*b ≤
        ((outsideNeighbors J Finset.univ S).card : ℝ)*b := by exact_mod_cast Nat.mul_le_mul_right b outer
  · have loc := localExp U sub (nonS.image _) (by simpa [count] using bound)
    simpa [count] using loc.le.trans cmp
  · have glob := globalExp U sub (nonS.image _) (by simpa [count] using bound)
    simpa [count] using glob.trans cmp

/-- Case C: bounded maximum degree and average degree at least 4.5. -/
theorem fixed_girth_four_and_half (b : ℕ) (hb : 0 < b) :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ x, G.degree x ≤ b) →
    9*Fintype.card V ≤ 4*G.edgeFinset.card → HasPowerCycle G := by
  classical
  obtain ⟨g₁,extract⟩ := expansion_with_fixed_incidence (9/2) (2202/1000)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g₂,n₁,close⟩ := power_cycle_from_separated_core b hb
  obtain ⟨n₂,robust⟩ := eventual_short_cycles_after_deletion b hb
  refine ⟨max (max g₁ g₂) (max n₁ n₂),?_⟩
  intro V _ _ _ G _ big cap dense
  have gg := (le_max_left ..).trans big
  have nn := (le_max_right ..).trans big
  have avg : (9/2 : ℝ)*Fintype.card V ≤ 2*G.edgeFinset.card := by
    have h : 9*(Fintype.card V : ℝ) ≤ 4*(G.edgeFinset.card : ℝ) := by exact_mod_cast dense
    linarith
  obtain ⟨H,non,order,inc,globalExp,localExp⟩ := extract V G b ((le_max_left ..).trans gg) cap avg
  apply close G H (2202/1000) non ((le_max_right ..).trans gg)
    (((le_max_left ..).trans nn).trans order) cap (by norm_num) inc globalExp localExp
  let J := G.induce (H : Set V)
  intro avoid
  have edgeBound : 2202*Fintype.card ↥H ≤ 1000*J.edgeFinset.card := by
    have h := inc H (Finset.Subset.refl H)
    rw [inside_card] at h
    change (2202/1000:ℝ)*H.card ≤ (J.edgeFinset.card:ℝ)-_ at h
    rw [Fintype.card_coe]
    exact_mod_cast (show (2202:ℝ)*H.card ≤ 1000*J.edgeFinset.card by
      linarith [show (0:ℝ) ≤ (insideEdges G (H \ H)).card by positivity])
  have degrees (v : ↥H) : J.degree v ≤ b := by
    let e := Embedding.induce (G := G) (H : Set V)
    have upper := Fintype.card_le_of_injective _ (e.mapNeighborSet v).injective
    simp only [card_neighborSet_eq_degree] at upper
    exact upper.trans (cap _)
  simpa using robust J (by simpa using ((le_max_right ..).trans nn).trans order) degrees avoid (Or.inl edgeBound)

end Erdos64.FixedOrdinaryGirth
