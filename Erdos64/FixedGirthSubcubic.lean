import Erdos64.FixedGirthDenseDeletion

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

theorem induced_outer_count_in_domain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (S : Finset ↥H) :
    (outsideNeighbors G H (S.image Subtype.val)).card ≤
      (outsideNeighbors (G.induce (H : Set V)) Finset.univ S).card := by
  classical
  let J := G.induce (H : Set V)
  let N := outsideNeighbors J Finset.univ S
  have sub : outsideNeighbors G H (S.image Subtype.val) ⊆ N.image Subtype.val := by
    intro x hx
    obtain ⟨off,y,hy,adj⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    let u : ↥H := ⟨x,(Finset.mem_sdiff.mp off).1⟩
    have out : u ∉ S := fun hit => (Finset.mem_sdiff.mp off).2 (Finset.mem_image.mpr ⟨u,hit,rfl⟩)
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,out⟩,v,hv,adj⟩,rfl⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- Case A of the fixed ordinary girth theorem, with no expansion,
connectivity, marked-cycle or deletion assumptions on the input graph. -/
theorem fixed_girth_subcubic :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ x, G.degree x ≤ 3) →
    299*Fintype.card V ≤ 200*G.edgeFinset.card → HasPowerCycle G := by
  classical
  obtain ⟨g₁,extract⟩ := expansion_with_fixed_incidence (299/100) (1492/1000)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g₂,n₁,network⟩ := fixed_girth_expander_power_cycle 3 200000 (by decide)
  obtain ⟨n₂,robust⟩ := eventual_short_cycles_after_deletion 3 (by decide)
  refine ⟨max (max g₁ g₂) (max n₁ n₂),?_⟩
  intro V _ _ _ G _ big cap dense
  have gg := (le_max_left ..).trans big
  have nn := (le_max_right ..).trans big
  have avg : (299/100 : ℝ)*Fintype.card V ≤ 2*G.edgeFinset.card := by
    have h : 299*(Fintype.card V : ℝ) ≤ 200*(G.edgeFinset.card : ℝ) := by exact_mod_cast dense
    linarith
  obtain ⟨H,non,order,inc,globalExp,localExp⟩ := extract V G 3 ((le_max_left ..).trans gg) cap avg
  let J := G.induce (H : Set V)
  letI : Nonempty ↥(H : Set V) := ⟨⟨non.choose,non.choose_spec⟩⟩
  let e := Embedding.induce (G := G) (H : Set V)
  have lift : HasPowerCycle J → HasPowerCycle G := by
    rintro ⟨k,hk,x,p,hp,len⟩
    exact ⟨k,hk,e x,p.map e.toHom,hp.map e.injective,(Walk.length_map ..).trans len⟩
  apply lift
  by_contra avoid
  have incidence := induced_incidence_bound G H (fun S h => le_trans
    (mul_le_mul_of_nonneg_right (by norm_num : (149/100:ℝ) ≤ 1492/1000) (Nat.cast_nonneg _)) (inc S h))
  have degrees (v : ↥H) : 2 ≤ J.degree v ∧ J.degree v ≤ 3 := by
    have lower := incidence {v}
    have sum := local_degree_sum J {v}
    simp only [Finset.card_singleton,Finset.sum_singleton] at lower sum
    change 149*1+100*(insideEdges J (Finset.univ \ {v})).card ≤ 100*J.edgeFinset.card at lower
    have upper := Fintype.card_le_of_injective _ (e.mapNeighborSet v).injective
    simp only [card_neighborSet_eq_degree] at upper
    exact ⟨by omega,upper.trans (cap _)⟩
  have gJ : G.girth ≤ J.girth := by
    obtain ⟨x,p,hp,len⟩ := J.exists_girth_eq_length.mpr
      (HighEvenGirth.not_acyclic_of_min_two (fun x => (degrees x).1))
    have h := G.girth_le_length (hp.map e.injective (f := e.toHom))
    simpa [len] using h
  have edgeBound : 1492*Fintype.card ↥H ≤ 1000*J.edgeFinset.card := by
    have h := inc H (Finset.Subset.refl H)
    rw [inside_card] at h
    change (1492/1000:ℝ)*H.card ≤ (J.edgeFinset.card:ℝ)-_ at h
    rw [Fintype.card_coe]
    exact_mod_cast (show (1492:ℝ)*H.card ≤ 1000*J.edgeFinset.card by
      linarith [show (0:ℝ) ≤ (insideEdges G (H \ H)).card by positivity])
  have nJ : max n₁ n₂ ≤ Fintype.card ↥H := by simpa using nn.trans order
  have short := robust J ((le_max_right ..).trans nJ) (fun x => (degrees x).2) avoid
    (Or.inr ⟨by decide,edgeBound⟩)
  apply avoid
  apply network J (((le_max_right ..).trans gg).trans gJ) ((le_max_left ..).trans nJ) degrees _ _ short
  · intro u p _ hp long
    exact degree_marks_of_subcubic_incidence J p hp long (fun x => (degrees x).2) incidence
  all_goals intro S nonS bound
  all_goals
    let U := S.image Subtype.val
    have sub : U ⊆ H := fun x hx => by obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx; exact v.property
    have count : U.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have outer := induced_outer_count_in_domain G H S
    have cmp : ((outsideNeighbors G H U).card : ℝ)*3 ≤
        ((outsideNeighbors J Finset.univ S).card : ℝ)*3 := by exact_mod_cast Nat.mul_le_mul_right 3 outer
  · have loc := localExp U sub (nonS.image _) (by simpa [count] using bound)
    simpa [count] using loc.le.trans cmp
  · have glob := globalExp U sub (nonS.image _) (by simpa [count] using bound)
    simpa [count] using glob.trans cmp

/-- A single girth threshold works for every nonempty finite cubic graph. -/
theorem fixed_girth_cubic :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ x, G.degree x = 3) → HasPowerCycle G := by
  obtain ⟨g, subcubic⟩ := fixed_girth_subcubic
  refine ⟨g, ?_⟩
  intro V _ _ _ G _ girth cubic
  apply subcubic G girth (fun x => (cubic x).le)
  have count := G.sum_degrees_eq_twice_card_edges
  simp only [cubic, Finset.sum_const, Finset.card_univ, smul_eq_mul] at count
  omega

end Erdos64.FixedOrdinaryGirth
