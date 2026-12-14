import Erdos64.FixedGirthRamsey
import Erdos64.FixedGirthRing

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph

/-- The four low centers alternate with the four high centers. -/
def alternatingCenter : Fin 8 → Fin 8 := ![0,4,1,5,2,6,3,7]

private def edgeIndices (i : Fin 8) : Fin 2 ↪o Fin 8 :=
  let a := alternatingCenter i
  let b := alternatingCenter (i+1)
  OrderEmbedding.ofStrictMono ![min a b,max a b]
    ((by decide : ∀ j : Fin 8, StrictMono
      ![min (alternatingCenter j) (alternatingCenter (j+1)),
        max (alternatingCenter j) (alternatingCenter (j+1))]) i)

private def turnIndices (i : Fin 8) : Fin 3 ↪o Fin 8 :=
  let a := alternatingCenter (i-1)
  let b := alternatingCenter i
  let c := alternatingCenter (i+1)
  let f : Fin 8 → Fin 8 → Fin 8 → Fin 3 → Fin 8 := fun x y z =>
    if y < 4 then ![y,min x z,max x z] else ![min x z,max x z,y]
  OrderEmbedding.ofStrictMono (f a b c) ((by decide : ∀ j : Fin 8, StrictMono
    (f (alternatingCenter (j-1)) (alternatingCenter j) (alternatingCenter (j+1)))) i)

private def turnCoordinate (i : Fin 8) : Fin 3 := if alternatingCenter i < 4 then 0 else 2

private theorem ends_order (i : Fin 8) :
    (edgeIndices i 0 = alternatingCenter i ∧ edgeIndices i 1 = alternatingCenter (i+1)) ∨
    (edgeIndices i 1 = alternatingCenter i ∧ edgeIndices i 0 = alternatingCenter (i+1)) :=
  by revert i; decide

private theorem neighbors_order (i : Fin 8) :
    let a := turnIndices i
    let j := turnCoordinate i
    a j = alternatingCenter i ∧
      ((a (j+1) = alternatingCenter (i-1) ∧ a (j+2) = alternatingCenter (i+1)) ∨
       (a (j+2) = alternatingCenter (i-1) ∧ a (j+1) = alternatingCenter (i+1))) := by
  revert i
  decide

variable {V : Type*} {G : SimpleGraph V}

/-- Each block turns inside one center and leaves it along the next
adjustable chain. The closing edge runs from center seven to center zero. -/
def alternatingBlocks (e : Fin 8 ↪o ℕ) (edge : ℕ → ℕ → RingSegment G)
    (turn : ℕ → ℕ → ℕ → RingSegment G) : List (List (RingSegment G)) :=
  (List.finRange 8).map fun i =>
    let a := fun j => e (alternatingCenter j)
    [turn (a i) (a (i-1)) (a (i+1)),edge (a i) (a (i+1))]

/-- Color by the actual all-short chain lengths and center-turn lengths.
Reversing either path preserves its length. The resulting cyclic list
has base length divisible by four. -/
theorem exists_aligned_alternating_lengths :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
    ∀ (edge : ℕ → ℕ → ℕ) (turn : ℕ → ℕ → ℕ → ℕ),
    (∀ x y, (edge x y) = (edge y x)) →
    (∀ x y z, (turn x y z) = (turn x z y)) →
    ∃ e : Fin 8 ↪o ℕ, (∀ i, e i ∈ S) ∧
      let v := fun i => e (alternatingCenter i)
      4 ∣ ((List.finRange 8).map fun i => turn (v i) (v (i-1)) (v (i+1)) + edge (v i) (v (i+1))).sum := by
  obtain ⟨N,select⟩ := ordered_homogeneous_centers
  refine ⟨N,?_⟩
  intro S size edge turn symEdge symTurn
  let pair := fun a : Fin 2 ↪o ℕ => Fin.ofNat 4 (edge (a 0) (a 1))
  let triple := fun (a : Fin 3 ↪o ℕ) (j : Fin 3) =>
    Fin.ofNat 4 (turn (a j) (a (j+1)) (a (j+2)))
  obtain ⟨e,inside,d,c,pairs,triples⟩ := select S size pair triple
  refine ⟨e,inside,?_⟩
  let v := fun i => e (alternatingCenter i)
  have edgeMod (i : Fin 8) : (edge (v i) (v (i+1))) ≡ d.val [MOD 4] := by
    have h := congrArg Fin.val (pairs (edgeIndices i))
    change (edge (e (edgeIndices i 0)) (e (edgeIndices i 1))) % 4 = d.val at h
    rw [Nat.ModEq,Nat.mod_eq_of_lt d.isLt]
    rcases ends_order i with ⟨x,y⟩|⟨y,x⟩
    · simpa [Nat.ModEq,v,x,y] using h
    · simpa [Nat.ModEq,v,x,y,symEdge (e (alternatingCenter (i+1))) (e (alternatingCenter i))] using h
  have turnMod (i : Fin 8) : (turn (v i) (v (i-1)) (v (i+1))) ≡
      (c (turnCoordinate i)).val [MOD 4] := by
    let j := turnCoordinate i
    have h := congrArg Fin.val (congrFun (triples (turnIndices i)) j)
    change (turn (e (turnIndices i j)) (e (turnIndices i (j+1)))
      (e (turnIndices i (j+2)))) % 4 = (c j).val at h
    rw [Nat.ModEq,Nat.mod_eq_of_lt (c j).isLt]
    obtain ⟨pivot,⟨x,y⟩|⟨y,x⟩⟩ := neighbors_order i
    · simpa [Nat.ModEq,v,j,pivot,x,y] using h
    · simpa [Nat.ModEq,v,j,pivot,x,y,symTurn (v i) (v (i+1)) (v (i-1))] using h
  let length := fun i : Fin 8 => (turn (v i) (v (i-1)) (v (i+1))) + (edge (v i) (v (i+1)))
  let residue := fun i : Fin 8 => (c (turnCoordinate i)).val + d.val
  have sumEq (is : List (Fin 8)) : (is.map length).sum ≡ (is.map residue).sum [MOD 4] := by
    induction is with
    | nil => rfl
    | cons i is ih => exact ((turnMod i).add (edgeMod i)).add ih
  change 4 ∣ ((List.finRange 8).map length).sum
  have h := sumEq (List.finRange 8)
  change _ % 4 = _ % 4 at h
  have total : ((List.finRange 8).map residue).sum = 4*(c 0).val + 4*(c 2).val + 8*d.val := by
    let a := (c 0).val + d.val
    let b := (c 2).val + d.val
    change a + (b + (a + (b + (a + (b + (a + (b + 0))))))) = _
    dsimp [a,b]
    omega
  rw [total] at h
  omega

theorem exists_aligned_alternating_blocks :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
    ∀ (edge : ℕ → ℕ → RingSegment G) (turn : ℕ → ℕ → ℕ → RingSegment G),
    (∀ x y, (edge x y).base = (edge y x).base) →
    (∀ x y z, (turn x y z).base = (turn x z y).base) →
    ∃ e : Fin 8 ↪o ℕ, (∀ i, e i ∈ S) ∧
      4 ∣ ((alternatingBlocks e edge turn).flatten.map RingSegment.base).sum := by
  obtain ⟨N,select⟩ := exists_aligned_alternating_lengths
  refine ⟨N,?_⟩
  intro S size edge turn symEdge symTurn
  obtain ⟨e,inside,aligned⟩ := select S size (fun x y => (edge x y).base)
    (fun x y z => (turn x y z).base) symEdge symTurn
  refine ⟨e,inside,?_⟩
  let v := fun i => e (alternatingCenter i)
  let length := fun i : Fin 8 => (turn (v i) (v (i-1)) (v (i+1))).base + (edge (v i) (v (i+1))).base
  have len (is : List (Fin 8)) : ((is.map fun i =>
      [turn (v i) (v (i-1)) (v (i+1)),edge (v i) (v (i+1))]).flatten.map RingSegment.base).sum =
      (is.map length).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,List.sum_cons,
        List.map_nil,List.sum_nil,Nat.add_zero,ih,length]
  change 4 ∣ ((List.map _ (List.finRange 8)).flatten.map RingSegment.base).sum
  rw [len]
  exact aligned

/-- Geometric assembly in the selected order. Distinct chain cores and
distinct centers are disjoint; at a chain/turn contact exactly one of
the two paths starts there. -/
theorem power_cycle_of_eight_turns (T E : Fin 8 → RingSegment G)
    (threshold k : ℕ) (hk : 2 ≤ k) (target : 4*threshold = 2^k)
    (leave : ∀ i, (T i).dst = (E i).src)
    (arrive : ∀ i, (E i).dst = (T (i+1)).src)
    (chains : ∀ i j, i ≠ j → Disjoint (E i).core (E j).core)
    (centers : ∀ i j, i ≠ j → Disjoint (T i).core (T j).core)
    (contacts : ∀ i j x, x ∈ (E i).core → x ∈ (T j).core →
      x = (E i).src ∨ x = (T j).src)
    (bracket : ∀ i, 2*((T i).base + (E i).base) ≤ threshold ∧
      threshold ≤ 2*((T i).base + (E i).base + 4*((T i).capacity + (E i).capacity)))
    (aligned : 4 ∣ (((List.finRange 8).map fun i => [T i,E i]).flatten.map RingSegment.base).sum) :
    HasPowerCycle G := by
  let blocks := (List.finRange 8).map fun i => [T i,E i]
  have mix (i j) : Disjoint (E i).owned (T j).owned := by
    apply Set.disjoint_left.mpr
    intro x he ht
    exact (contacts i j x he.1 ht.1).elim he.2 ht.2
  have separate (s t : RingSegment G) (off : Disjoint s.core t.core) :
      Disjoint s.owned t.owned := Set.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp off hx.1 hy.1
  refine power_cycle_of_bracketed_ring blocks threshold k hk (by simp [blocks]) target ?_ aligned ?_ ?_ ?_
  · intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    simpa using bracket i
  · apply List.pairwise_flatten.mpr
    constructor
    · intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      simpa using (mix i i).symm
    · apply (List.pairwise_map ..).mpr
      apply (List.nodup_finRange 8).imp
      intro i j ne x hx y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact separate _ _ (centers i j ne)
      · exact (mix j i).symm
      · exact mix i j
      · exact separate _ _ (chains i j ne)
  · change List.IsChain _ [T 0, E 0, T 1, E 1, T 2, E 2, T 3, E 3, T 4, E 4, T 5, E 5, T 6, E 6, T 7, E 7]
    simp only [List.isChain_cons_cons]
    exact ⟨leave 0, arrive 0, leave 1, arrive 1, leave 2, arrive 2, leave 3, arrive 3,
      leave 4, arrive 4, leave 5, arrive 5, leave 6, arrive 6, leave 7, .singleton _⟩
  · intro s hs t ht
    change s ∈ some (E 7) at hs
    change t ∈ some (T 0) at ht
    obtain rfl := Option.mem_some_iff.mp hs
    obtain rfl := Option.mem_some_iff.mp ht
    exact arrive 7

end Erdos64.FixedOrdinaryGirth
