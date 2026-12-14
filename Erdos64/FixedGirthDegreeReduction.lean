import Erdos64.FixedGirthAverage
import Erdos64.PackingApplication

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

private theorem cyclic_of_edge_count {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (dense : Fintype.card V < H.edgeFinset.card) : ¬ H.IsAcyclic := by
  apply HighEvenGirth.not_acyclic_of_excess
  simpa only [Nat.card_eq_fintype_card, ← Set.toFinset_card H.edgeSet] using dense

/-- The reduction of section 4.5 with a budget on the total degree of the
deleted vertices. A zero deletion budget gives the bounded-degree theorem. -/
theorem fixed_girth_of_light_deletion (b : ℕ) (hb : 0 < b) :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ v, 3 ≤ G.degree v) →
    ∀ X : Finset V, (∀ v ∉ X, G.degree v ≤ b) →
      500*(∑ v ∈ X, G.degree v) ≤ Fintype.card V → HasPowerCycle G := by
  classical
  obtain ⟨g₁,subcubic⟩ := fixed_girth_subcubic
  obtain ⟨g₂,above⟩ := fixed_girth_above_three b hb (1/200) (by norm_num) (by norm_num)
  refine ⟨max g₁ g₂,?_⟩
  intro V _ _ decV G _ big minG X cap budget
  have eqDec : decV = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst decV
  have npos := Fintype.card_pos (α := V)
  by_cases small : 100*(∑ v, (G.degree v - 3)) ≤ Fintype.card V
  · obtain ⟨D,deg,dense⟩ := subcubic_density G minG small
    let H := G.deleteEdges D
    have excess : Fintype.card V < (G.deleteEdges D).edgeFinset.card := by omega
    have girth := girth_anti (G.deleteEdges_le D) (cyclic_of_edge_count _ excess)
    obtain ⟨k,hk,v,p,hp,len⟩ := subcubic H (((le_max_left ..).trans big).trans girth)
      (fun v => by simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using deg v) dense
    exact ⟨k,hk,v,p.mapLe (G.deleteEdges_le D),hp.mapLe _,by simpa using len⟩
  · let S := (↑X : Set V)ᶜ
    let H := G.induce S
    have handshake := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun v _ => Nat.sub_add_cancel (minG v))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      G.sum_degrees_eq_twice_card_edges] at handshake
    have dense := density_after_high_degree_deletion G X (by omega) budget
    have order : Fintype.card S ≤ Fintype.card V :=
      Fintype.card_le_of_injective (Subtype.val : S → V) Subtype.val_injective
    change 1503*Fintype.card V < 1000*H.edgeFinset.card at dense
    have excess : Fintype.card S < H.edgeFinset.card := by omega
    obtain ⟨v,p,hp,len⟩ := H.exists_girth_eq_length.mpr (cyclic_of_edge_count H excess)
    letI : Nonempty S := ⟨v⟩
    let e := Embedding.induce (G := G) S
    have girth : G.girth ≤ H.girth := by simpa [len] using G.girth_le_length (hp.map e.injective (f := e.toHom))
    have maxH (v : S) : H.degree v ≤ b := by
      have h := Fintype.card_le_of_injective _ (e.mapNeighborSet v).injective
      simp only [card_neighborSet_eq_degree] at h
      exact h.trans (cap _ v.property)
    have count : 601*Fintype.card S ≤ 400*H.edgeFinset.card := by omega
    have realCount : 601*(Fintype.card S:ℝ) ≤ 400*H.edgeFinset.card := by exact_mod_cast count
    obtain ⟨k,hk,x,q,hq,l⟩ := above H (((le_max_right ..).trans big).trans girth) maxH (by linarith)
    exact ⟨k,hk,e x,q.map e.toHom,hq.map e.injective,(Walk.length_map ..).trans l⟩

theorem fixed_girth_bounded_degree (b : ℕ) (hb : 0 < b) :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], g ≤ G.girth → (∀ v, 3 ≤ G.degree v) →
      (∀ v, G.degree v ≤ b) → HasPowerCycle G := by
  obtain ⟨g,reduce⟩ := fixed_girth_of_light_deletion b hb
  refine ⟨g,?_⟩
  intro V _ _ _ G _ girth minG cap
  exact reduce G girth minG ∅ (fun v _ => cap v) (by simp)

end Erdos64.FixedOrdinaryGirth
