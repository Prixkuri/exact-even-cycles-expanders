import Erdos64.FixedGirthSubcubicMarks

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Apply the ambient cycle marks after passing to a deeper induced
layer. Degree and exit edges are still measured in the ambient graph. -/
theorem deeper_layer_marked_routes (G : SimpleGraph V) [DecidableRel G.Adj]
    (marked : ∀ {u : V} (c : G.Walk u u) [NeZero c.length], c.IsCycle → 6 ≤ c.length →
      ∃ B : Finset (ZMod c.length), (∀ x ∈ B, 3 ≤ G.degree (c.getVert x.val)) ∧
        49*c.length ≤ 100*B.card ∧ ∀ x : ZMod c.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B)
    (D : Finset V) {u : ↥D} (c : (G.induce (D : Set V)).Walk u u)
    (cycle : c.IsCycle) (shortest : c.length = (G.induce (D : Set V)).girth) (long : 6 ≤ c.length) :
    ∃ a w : ↥D, a ≠ w ∧ a ∈ c.support ∧ w ∈ c.support ∧
      (∃ v, G.Adj a.val v ∧ v ∉ c.support.toFinset.image Subtype.val) ∧
      (∃ z, G.Adj w.val z ∧ z ∉ c.support.toFinset.image Subtype.val) ∧
      ∃ p q : (G.induce (D : Set V)).Walk a w, p.IsPath ∧ q.IsPath ∧
        p.support ⊆ c.support ∧ q.support ⊆ c.support ∧ p.length+q.length = c.length ∧
        (p.length = q.length+1 ∨ p.length = q.length+2 ∨ p.length = q.length+4) := by
  let e := Embedding.induce (G := G) (D : Set V)
  let C := c.map e.toHom
  have len : C.length = c.length := Walk.length_map ..
  letI : NeZero c.length := ⟨by omega⟩
  letI : NeZero C.length := ⟨by omega⟩
  let marks (t : ℕ) [NeZero t] := ∃ B : Finset (ZMod t),
    (∀ x ∈ B, 3 ≤ G.degree (c.getVert x.val).val) ∧ 49*t ≤ 100*B.card ∧
    ∀ x : ZMod t, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B
  have first := marked C (cycle.map e.injective) (by omega)
  have vert {a b : ↥D} (p : (G.induce (D : Set V)).Walk a b) (i : ℕ) :
      (p.map e.toHom).getVert i = (p.getVert i).val := by
    induction p generalizing i with
    | nil => simp [e]; rfl
    | cons h p ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  have onMapped : marks C.length := by
    obtain ⟨B,high,count,runs⟩ := first
    exact ⟨B,fun x hx => vert c x.val ▸ high x hx,count,runs⟩
  have changeIndex {m n : ℕ} [NeZero m] [NeZero n] (eq : m = n) : marks m → marks n := by
    subst n; exact id
  obtain ⟨B,high,count,runs⟩ := changeIndex len onMapped
  exact marked_cycle_routes G D c cycle shortest long B high count runs

/-- Case A: the ambient expanding graph simultaneously works for every
subsequent choice of deeper layer and shortest cycle in that layer. -/
theorem subcubic_deep_routes :
    ∃ g : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V],
      g ≤ G.girth → (∀ x, G.degree x ≤ 3) → 299*Fintype.card V ≤ 200*G.edgeFinset.card →
      ∃ H : Finset V, H.Nonempty ∧ G.girth ≤ H.card ∧
        (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
          (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*3) ∧
        (∀ S ⊆ H, S.Nonempty → S.card ≤ ⌈Real.exp ((Real.logb 2 (scale H.card))^8)⌉₊ →
          (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card < ((outsideNeighbors G H S).card : ℝ)*3) ∧
        let J := G.induce (H : Set V)
        ∀ (D : Finset ↥H) {u : ↥D} (c : (J.induce (D : Set ↥H)).Walk u u),
          c.IsCycle → c.length = (J.induce (D : Set ↥H)).girth → 6 ≤ c.length →
          ∃ a w : ↥D, a ≠ w ∧ a ∈ c.support ∧ w ∈ c.support ∧
            (∃ v, J.Adj a.val v ∧ v ∉ c.support.toFinset.image Subtype.val) ∧
            (∃ z, J.Adj w.val z ∧ z ∉ c.support.toFinset.image Subtype.val) ∧
            ∃ p q : (J.induce (D : Set ↥H)).Walk a w, p.IsPath ∧ q.IsPath ∧
              p.support ⊆ c.support ∧ q.support ⊆ c.support ∧ p.length+q.length = c.length ∧
              (p.length = q.length+1 ∨ p.length = q.length+2 ∨ p.length = q.length+4) := by
  obtain ⟨g,extract⟩ := subcubic_expansion_with_cycle_marks (V := V)
  refine ⟨g,?_⟩
  intro G _ _ girth cap density
  obtain ⟨H,non,order,large,small,marked⟩ := extract G girth cap density
  exact ⟨H,non,order,large,small,fun D _ c hc shortest long =>
    deeper_layer_marked_routes _ marked D c hc shortest long⟩

end Erdos64.FixedOrdinaryGirth
