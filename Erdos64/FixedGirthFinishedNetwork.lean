import Erdos64.FixedGirthCenterNetwork

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph

abbrev CenterIndex := Fin centerCount
abbrev CenterPair := {p : CenterIndex × CenterIndex // p.1 < p.2}

def targetCenter (t : CenterPair × Bool) : CenterIndex :=
  if t.2 then t.1.val.2 else t.1.val.1

/-- Use the live chains at their first threshold crossing. Their two
lead lengths and a center turn cost at most 2*L+D on each block. -/
theorem power_cycle_of_finished_network {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k R : ℕ}
    (A : CenterIndex → Finset V) (C : CenterPair → LiveChain G k R)
    (H cores : Finset V) (Y : CenterPair × Bool → Finset V)
    (F : ∀ t, CenterLead (chainTerminal C t) (A (targetCenter t)))
    (gap threshold cost stride charge L D exponent : ℕ)
    (finished : ∀ p, FinishedChain G (Finset.univ.biUnion A) gap threshold cost stride charge (C p))
    (packed : ∀ i j, i ≠ j → Disjoint (C i).vertices (C j).vertices)
    (coreSub : ∀ i, (C i).core ⊆ cores)
    (centers : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (diameter : ∀ i (u v : ↥(A i)), ∃ p : (G.induce (A i : Set V)).Walk u v, p.length ≤ D)
    (protectedCenters : ∀ t j, targetCenter t ≠ j → A j ⊆ Y t)
    (leads : ∀ t, (F t).path.length ≤ L ∧ Disjoint (F t).path.support.toFinset (Y t) ∧
      ∀ x ∈ (F t).path.support, x ∈ (chainTerminal C t).verts ∨ x ∈ H \ (cores ∪ Y t))
    (sep : ∀ t u, t ≠ u → Disjoint (F t).path.support.toFinset (F u).path.support.toFinset)
    (room : cost + (stride + 2*(2*L+D) + 8)*stride < threshold)
    (hk : 2 ≤ exponent) (target : 4*threshold = 2^exponent) : HasPowerCycle G := by
  classical
  letI : NeZero centerCount := ⟨by simp [centerCount]⟩
  have off (i : CenterPair) (j : CenterIndex) : Disjoint (C i).core (A j) := by
    have h := (finished i).2.2.2.2.1
    exact h.mono Finset.subset_union_right (fun x hx => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
  obtain ⟨P,ends,apart,hits⟩ := attached_chain_family C A targetCenter H cores Y F packed
    coreSub off protectedCenters (fun t => (leads t).2.1) (fun t => (leads t).2.2) sep
  apply power_cycle_of_unordered_center_network_at_bound G (Function.Embedding.refl _) A P D
    threshold exponent hk target _ centers apart _ diameter
  · intro p d hd
    let overhead := (F (p,false)).path.length + (F (p,true)).path.length + d
    have bound : overhead ≤ 2*L+D := by
      have left := (leads (p,false)).1
      have right := (leads (p,true)).1
      dsimp [overhead]; omega
    have hroom : cost + (stride + 2*overhead + 8)*stride < threshold := by
      apply lt_of_le_of_lt _ room
      exact Nat.add_le_add_left (Nat.mul_le_mul_right stride (by omega)) cost
    obtain ⟨lo,hi⟩ := finished_chain_brackets_target (finished p) hroom
    obtain ⟨_,_,base,steps⟩ := ends p
    rw [base,RingSegment.capacity,steps]
    dsimp [overhead] at lo hi
    omega
  · intro p
    rw [(ends p).1,(ends p).2.1]
    exact ⟨(F (p,false)).contact.property,(F (p,true)).contact.property⟩
  · exact hits

end Erdos64.FixedOrdinaryGirth
