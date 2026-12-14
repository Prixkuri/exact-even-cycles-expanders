import Erdos64.FixedGirthAlternation

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
variable {V I J : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k R : ℕ}

def chainTerminal (C : I → LiveChain G k R) (t : I × Bool) : ChainEnd G k R :=
  if t.2 then (C t.1).right else (C t.1).left

/-- Attach both leads of every chain. The localization from the lead
construction and the original packing suffice to keep the enlarged
chain cores disjoint and to identify every intersection with a center. -/
theorem attached_chain_family (C : I → LiveChain G k R) (A : J → Finset V)
    (target : I × Bool → J) (H cores : Finset V) (Y : I × Bool → Finset V)
    (F : ∀ t, CenterLead (chainTerminal C t) (A (target t)))
    (packed : ∀ i j, i ≠ j → Disjoint (C i).vertices (C j).vertices)
    (coreSub : ∀ i, (C i).core ⊆ cores)
    (offCenters : ∀ i j, Disjoint (C i).core (A j))
    (protectedCenters : ∀ t j, target t ≠ j → A j ⊆ Y t)
    (avoid : ∀ t, Disjoint (F t).path.support.toFinset (Y t))
    (loc : ∀ t x, x ∈ (F t).path.support →
      x ∈ (chainTerminal C t).verts ∨ x ∈ H \ (cores ∪ Y t))
    (sep : ∀ t u, t ≠ u → Disjoint (F t).path.support.toFinset (F u).path.support.toFinset) :
    ∃ P : I → RingSegment G,
      (∀ i, (P i).src = (F (i,false)).contact.val ∧ (P i).dst = (F (i,true)).contact.val ∧
        (P i).base = (F (i,false)).path.length + (C i).base + (F (i,true)).path.length ∧
        (P i).steps = (C i).steps) ∧
      (∀ i j, i ≠ j → Disjoint (P i).core (P j).core) ∧
      ∀ i j x, x ∈ (P i).core → x ∈ A j →
        (target (i,false) = j ∧ x = (P i).src) ∨ (target (i,true) = j ∧ x = (P i).dst) := by
  classical
  let L := fun t => (F t).path.support.toFinset
  have own (t : I × Bool) (x) (hx : x ∈ (F t).path.support) :
      x ∈ (chainTerminal C t).verts ∨ x ∉ (C t.1).core :=
    (loc t x hx).imp_right fun out hc => (Finset.mem_sdiff.mp out).2
      (Finset.mem_union_left _ (coreSub _ hc))
  have diff (i : I) : (i,false) ≠ (i,true) := by simp
  have routes (i : I) := (C i).between_contacts (F (i,false)) (F (i,true))
    (own (i,false)) (own (i,true)) (sep _ _ (diff i))
  let P (i : I) : RingSegment G := {
    src := (F (i,false)).contact.val
    dst := (F (i,true)).contact.val
    core := L (i,false) ∪ (C i).core ∪ L (i,true)
    base := (F (i,false)).path.length + (C i).base + (F (i,true)).path.length
    positive := by
      obtain ⟨p,_,len,_⟩ := routes i [] (List.nil_sublist _)
      have ne := fun eq => diff i (CenterLead.contacts_injective F sep eq)
      have pos : p.length ≠ 0 := fun zero => ne (Walk.eq_of_length_eq_zero zero)
      simp only [List.sum_nil,Nat.add_zero] at len
      omega
    steps := (C i).steps
    routes := routes i }
  have coreIn (i : I) : (C i).core ⊆ (C i).vertices := Finset.subset_union_right
  have endIn (t : I × Bool) : (chainTerminal C t).verts ⊆ (C t.1).vertices := by
    obtain ⟨i,b⟩ := t
    cases b
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
  have off (t : I × Bool) (j : I) (ne : t.1 ≠ j) : Disjoint (L t) (C j).core := by
    apply Finset.disjoint_left.mpr
    intro x hx hc
    rcases loc t x (List.mem_toFinset.mp hx) with h|h
    · exact Finset.disjoint_left.mp (packed _ _ ne) (endIn _ h) (coreIn _ hc)
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (coreSub _ hc))
  have touch (t : I × Bool) (j : J) (x) (hx : x ∈ L t) (ha : x ∈ A j) :
      target t = j ∧ x = (F t).contact.val := by
    by_cases eq : target t = j
    · exact ⟨eq,(F t).first x (List.mem_toFinset.mp hx) (eq ▸ ha)⟩
    · exact (Finset.disjoint_left.mp (avoid t) hx (protectedCenters _ _ eq ha)).elim
  refine ⟨P,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i j ne
    have leads (a b : Bool) := sep (i,a) (j,b) (fun eq => ne (congrArg Prod.fst eq))
    change Disjoint (L (i,false) ∪ (C i).core ∪ L (i,true)) (L (j,false) ∪ (C j).core ∪ L (j,true))
    simp only [Finset.disjoint_union_left,Finset.disjoint_union_right]
    exact ⟨⟨⟨⟨leads ..,(off _ _ ne.symm).symm⟩,leads ..⟩,
      ⟨⟨off _ _ ne,(packed i j ne).mono (coreIn i) (coreIn j)⟩,off _ _ ne⟩⟩,
      ⟨⟨leads ..,(off _ _ ne.symm).symm⟩,leads ..⟩⟩
  · intro i j x hx ha
    change x ∈ L (i,false) ∪ (C i).core ∪ L (i,true) at hx
    rcases Finset.mem_union.mp hx with hx|right
    · rcases Finset.mem_union.mp hx with left|core
      · exact Or.inl (touch _ _ _ left ha)
      · exact (Finset.disjoint_left.mp (offCenters i j) core ha).elim
    · exact Or.inr (touch _ _ _ right ha)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Realize the turn length used in the triple coloring as an actual
shortest simple path inside the center. -/
theorem shortest_center_turn (A : Finset V) (u v : ↥A) (ne : u ≠ v)
    (reach : (G.induce (A : Set V)).Reachable u v) :
    ∃ T : RingSegment G, T.src = u.val ∧ T.dst = v.val ∧ T.core ⊆ A ∧
      T.base = (G.induce (A : Set V)).dist u v ∧ T.steps = [] := by
  classical
  obtain ⟨p,simple,len⟩ := reach.exists_path_of_dist
  let e := Embedding.induce (G := G) (A : Set V)
  let q := p.map e.toHom
  have size : q.length = p.length := Walk.length_map ..
  have pos : 0 < q.length := by
    have nz : p.length ≠ 0 := fun zero => ne (Walk.eq_of_length_eq_zero zero)
    omega
  let T := RingSegment.turn q ((Walk.map_isPath_iff_of_injective e.injective).mpr simple) pos
  refine ⟨T,rfl,rfl,?_,size.trans len,rfl⟩
  intro x hx
  have mem := List.mem_toFinset.mp (show x ∈ q.support.toFinset from hx)
  rw [show q.support = p.support.map Subtype.val from Walk.support_map ..] at mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  exact y.property

omit [Fintype V] [DecidableRel G.Adj] in
/-- Close the eight attached chains using only distances inside their
respective centers. The contact classification rules out every extra
intersection with the chosen shortest turns. -/
theorem power_cycle_of_attached_octagon (A : Fin 8 → Finset V) (E : Fin 8 → RingSegment G)
    (u v : ∀ i, ↥(A i)) (distinct : ∀ i, u i ≠ v i)
    (reach : ∀ i, (G.induce (A i : Set V)).Reachable (u i) (v i))
    (start : ∀ i, (E i).src = (v i).val) (finish : ∀ i, (E i).dst = (u (i+1)).val)
    (packed : ∀ i j, i ≠ j → Disjoint (E i).core (E j).core)
    (apart : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (contact : ∀ i j x, x ∈ (E i).core → x ∈ A j →
      x = (E i).src ∨ (i+1 = j ∧ x = (E i).dst))
    (threshold k : ℕ) (hk : 2 ≤ k) (target : 4*threshold = 2^k) :
    let d := fun i => (G.induce (A i : Set V)).dist (u i) (v i)
    (∀ i, 2*(d i + (E i).base) ≤ threshold ∧
      threshold ≤ 2*(d i + (E i).base + 4*(E i).capacity)) →
    4 ∣ ((List.finRange 8).map fun i => d i + (E i).base).sum → HasPowerCycle G := by
  intro d bracket aligned
  choose T src dst core base steps using
    fun i => shortest_center_turn (A i) (u i) (v i) (distinct i) (reach i)
  refine power_cycle_of_eight_turns T E threshold k hk target
    (fun i => (dst i).trans (start i).symm)
    (fun i => (finish i).trans (src (i+1)).symm) packed
    (fun i j ne => (apart i j ne).mono (core i) (core j)) ?_ ?_ ?_
  · intro i j x he ht
    rcases contact i j x he (core j ht) with h|⟨rfl,h⟩
    · exact Or.inl h
    · exact Or.inr ((h.trans (finish i)).trans (src _).symm)
  · intro i
    simpa [RingSegment.capacity,steps,base,d] using bracket i
  · have lengths (xs : List (Fin 8)) :
        ((xs.map fun i => [T i,E i]).flatten.map RingSegment.base).sum =
        (xs.map fun i => d i + (E i).base).sum := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        simp only [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,List.sum_cons,
          List.map_nil,List.sum_nil,Nat.add_zero,ih,base,d]
    rwa [lengths]

end Erdos64.FixedOrdinaryGirth
