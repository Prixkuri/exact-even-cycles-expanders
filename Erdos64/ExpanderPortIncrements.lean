import Erdos64.ExpanderEscapeArcs
import Erdos64.FixedGirthMarkedExits
import Mathlib.Combinatorics.Hall.Finite

namespace Erdos64.ExpanderExactCycles

open Finset SimpleGraph
open scoped Classical

/-- For indices in increasing order, the two arc lengths are j-i and
n-(j-i). Their unsigned difference is the available increment. -/
def cyclePortIncrement {n : ℕ} (i j : Fin n) : ℕ :=
  ((n : ℤ) - 2 * ((j.val : ℤ) - i.val)).natAbs

def InPortTriple {P : Type*} (I : Finset P → Prop) (i j : P) : Prop :=
  ∃ T, I T ∧ T.card = 3 ∧ i ∈ T ∧ j ∈ T

noncomputable def positivePortIncrements {n : ℕ} (I : Finset (Fin n) → Prop) : Finset ℕ :=
  ((univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ InPortTriple I p.1 p.2).image
    fun p ↦ cyclePortIncrement p.1 p.2).erase 0

/-- The finite augmentation axiom suffices: a common divisor of all
positive arc increments divides two. Each singleton can be linked by an
independent pair to a fixed triple, and that pair extends to a triple. -/
theorem positivePortIncrements_gcd {n : ℕ} (I : Finset (Fin n) → Prop)
    (singleton : ∀ i, I {i})
    (augment : ∀ {A B}, I A → I B → A.card < B.card →
      ∃ e ∈ B \ A, I (insert e A))
    {a b c : Fin n} (ab : a < b) (bc : b < c) (base : I {a,b,c}) :
    (positivePortIncrements I).Nonempty ∧
      ((positivePortIncrements I).gcd id = 1 ∨ (positivePortIncrements I).gcd id = 2) := by
  classical
  let S := positivePortIncrements I
  let g := S.gcd id
  have card : ({a,b,c} : Finset (Fin n)).card = 3 := by
    simp [ab.ne,bc.ne,(ab.trans bc).ne]
  have divides (i j : Fin n) (lt : i < j) (pair : InPortTriple I i j) :
      (g : ℤ) ∣ (n : ℤ) - 2 * ((j.val : ℤ) - i.val) := by
    apply Int.dvd_natAbs.mp
    apply Int.natCast_dvd_natCast.mpr
    change g ∣ cyclePortIncrement i j
    by_cases zero : cyclePortIncrement i j = 0
    · simp [zero]
    · apply Finset.gcd_dvd (s := S) (f := id)
      exact mem_erase.mpr ⟨zero,mem_image.mpr ⟨(i,j),by simp [lt,pair],rfl⟩⟩
  have pair {i j : Fin n} (hi : i ∈ ({a,b,c} : Finset _)) (hj : j ∈ ({a,b,c} : Finset _)) :
      InPortTriple I i j := ⟨_,base,card,hi,hj⟩
  have h₁ := divides a b ab (pair (by simp) (by simp))
  have h₂ := divides b c bc (pair (by simp) (by simp))
  have h₃ := divides a c (ab.trans bc) (pair (by simp) (by simp))
  have circum : (g : ℤ) ∣ (n : ℤ) := by
    convert dvd_sub (dvd_add h₁ h₂) h₃ using 1
    ring
  let R (i j : Fin n) := (g : ℤ) ∣ 2 * ((j.val : ℤ) - i.val)
  have forward {i j : Fin n} (lt : i < j) (p : InPortTriple I i j) : R i j := by
    simpa [R] using dvd_sub circum (divides i j lt p)
  have symm {i j : Fin n} (h : R i j) : R j i := by
    dsimp [R] at *
    convert dvd_neg.mpr h using 1
    ring
  have trans {i j k : Fin n} (h : R i j) (h' : R j k) : R i k := by
    dsimp [R] at *
    convert dvd_add h h' using 1
    ring
  have rel {i j : Fin n} (p : InPortTriple I i j) : R i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact forward h p
    · simp [R]
    · obtain ⟨T,hT,size,hi,hj⟩ := p
      exact symm (forward h ⟨T,hT,size,hj,hi⟩)
  have toBase (i : Fin n) : R i a := by
    obtain ⟨e,he,next⟩ := augment (singleton i) base (by simp [card])
    obtain ⟨eB,ei⟩ := mem_sdiff.mp he
    have size : (insert e {i} : Finset _).card = 2 := by simp [card_insert_of_notMem ei]
    obtain ⟨f,hf,third⟩ := augment next base (by omega)
    have p : InPortTriple I i e := ⟨_,third,
      by rw [card_insert_of_notMem (mem_sdiff.mp hf).2,size],by simp,by simp⟩
    exact trans (rel p) (rel (pair eB (by simp)))
  have enough : 1 < n := by
    have := c.isLt
    change a.val < b.val at ab
    change b.val < c.val at bc
    omega
  have two := trans (toBase ⟨0,by omega⟩) (symm (toBase ⟨1,enough⟩))
  have dvdTwo : g ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa [R] using two)
  have bounds := Nat.le_of_dvd (by decide : 0 < 2) dvdTwo
  have pos : g ≠ 0 := fun h ↦ by simp [h] at dvdTwo
  refine ⟨?_,by change g = 1 ∨ g = 2; omega⟩
  by_contra! empty
  exact pos (by simp [g,S,Finset.not_nonempty_iff_eq_empty.mp empty])

theorem cycle_paths_of_port_indices {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) {i j : Fin c.length} (lt : i < j) :
    ∃ p q : G.Walk (c.getVert i.val) (c.getVert j.val), p.IsPath ∧ q.IsPath ∧
      p.support ⊆ c.support ∧ q.support ⊆ c.support ∧
      q.length = p.length + cyclePortIncrement i j := by
  classical
  let d := j.val - i.val
  let r := c.rotate (c.getVert_mem_support i.val)
  have less : i.val < j.val := lt
  have pos : 0 < d := Nat.sub_pos_of_lt less
  have dj : i.val + d = j.val := by dsimp [d]; omega
  have lim : d < c.length := by have := j.isLt; omega
  have len : r.length = c.length := by
    dsimp only [r]
    rw [Walk.rotate,Walk.length_append,add_comm,← Walk.length_append,Walk.take_spec]
  have endEq : r.getVert d = c.getVert j.val := by
    dsimp only [r]
    rw [Erdos64.FixedOrdinaryGirth.rotated_cycle_index c hc _ _ i.isLt lim,
      dj,Nat.mod_eq_of_lt j.isLt]
  obtain ⟨p,q,hp,hq,lp,lq,sp,sq⟩ := Erdos64.FixedOrdinaryGirth.complementary_cycle_paths_on_cycle
    r (hc.rotate _) pos (len.symm ▸ lim)
  have sub : r.support ⊆ c.support := by
    intro z hz
    rw [← Walk.mem_verts_toSubgraph] at hz ⊢
    simpa [r,Walk.toSubgraph_rotate] using hz
  rw [len] at lq
  have delta : (cyclePortIncrement i j : ℤ) = |(q.length : ℤ) - p.length| := by
    rw [cyclePortIncrement,Int.natCast_natAbs]
    congr 1
    omega
  by_cases order : p.length ≤ q.length
  · rw [abs_of_nonneg (by omega)] at delta
    exact ⟨p.copy rfl endEq,q.copy rfl endEq,by simpa using hp,by simpa using hq,
      by simpa using sp.trans sub,by simpa using sq.trans sub,by simp; omega⟩
  · rw [abs_of_neg (by omega)] at delta
    exact ⟨q.copy rfl endEq,p.copy rfl endEq,by simpa using hq,by simpa using hp,
      by simpa using sq.trans sub,by simpa using sp.trans sub,by simp; omega⟩

/-- Assemble the escape gadget from a finite linkability system on the
actual cycle positions. Only pairs occurring in linkable triples are used. -/
theorem hasEscapeArcs_of_port_augmentation {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [LocallyFinite G] {D : ℕ} {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (I : Finset (Fin c.length) → Prop) (single : ∀ i, I {i})
    (aug : ∀ {A B}, I A → I B → A.card < B.card → ∃ e ∈ B \ A, I (insert e A))
    {a b f : Fin c.length} (ab : a < b) (bf : b < f) (triple : I {a,b,f})
    (escape : ∀ i j, i < j → InPortTriple I i j →
      SimultaneousEscape G D c.support.toFinset (c.getVert i.val) (c.getVert j.val)) :
    HasEscapeArcs G D := by
  classical
  obtain ⟨nonempty,gcd⟩ := positivePortIncrements_gcd I single aug ab bf triple
  refine ⟨_,nonempty,gcd,?_⟩
  intro s hs
  obtain ⟨nz,mem⟩ := mem_erase.mp hs
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp mem
  obtain ⟨lt,pair⟩ := (mem_filter.mp h).2
  obtain ⟨p,q,hp,hq,sp,sq,len⟩ := cycle_paths_of_port_indices c hc lt
  exact ⟨Nat.pos_of_ne_zero nz,_,_,_,p,q,hp,hq,fun _ h ↦ List.mem_toFinset.mpr (sp h),
    fun _ h ↦ List.mem_toFinset.mpr (sq h),len,escape i j lt pair⟩

/-- Hall's inequalities for an injective choice of successors on a finite
set of left vertices. The right side may be an infinite ambient type. -/
def HasSuccessorMatching {L R : Type*} [DecidableEq R] (N : L → Finset R) (A : Finset L) :=
  ∀ X ⊆ A, X.card ≤ (X.biUnion N).card

theorem successorMatching_iff {L R : Type*} [DecidableEq R] (N : L → Finset R) (A : Finset L) :
    HasSuccessorMatching N A ↔ ∃ f : ↥A → R, Function.Injective f ∧ ∀ a : ↥A, f a ∈ N a.val := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' (fun a : ↥A ↦ N a)]
  constructor
  · intro hall T
    let X := T.image Subtype.val
    have sub : X ⊆ A := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact a.property
    have bound := hall X sub
    have eq : X.biUnion N = T.biUnion (fun a ↦ N a.val) := by
      ext z
      simp [X]
    rw [eq] at bound
    simpa [X,card_image_of_injective _ Subtype.val_injective] using bound
  · intro hall X sub
    let f : ↥X ↪ ↥A := ⟨fun a ↦ ⟨a.val,sub a.property⟩,fun _ _ h ↦
      Subtype.ext (congrArg (fun a : ↥A ↦ a.val) h)⟩
    have bound := hall (univ.map f)
    rw [card_map,card_univ,Fintype.card_coe] at bound
    apply bound.trans
    apply card_le_card
    apply biUnion_subset.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact subset_biUnion_of_mem N i.property

/-- Augmentation for the finite successor networks. A tight set has
exactly as many successor options as vertices. The largest tight set
contains all tight subsets, so it accounts for every blocked insertion. -/
theorem successorMatching_augment {L R : Type*} [DecidableEq L] [DecidableEq R]
    (N : L → Finset R) {A B : Finset L} (hA : HasSuccessorMatching N A)
    (hB : HasSuccessorMatching N B) (size : A.card < B.card) :
    ∃ e ∈ B \ A, HasSuccessorMatching N (insert e A) := by
  classical
  let tight := A.powerset.filter fun X ↦ (X.biUnion N).card = X.card
  have empty : ∅ ∈ tight := by simp [tight]
  obtain ⟨T,hT,maximal⟩ := tight.exists_max_image Finset.card ⟨∅,empty⟩
  have info {X} : X ∈ tight ↔ X ⊆ A ∧ (X.biUnion N).card = X.card := by simp [tight]
  obtain ⟨tA,eqT⟩ := info.mp hT
  have contains {X} (hX : X ∈ tight) : X ⊆ T := by
    obtain ⟨xA,eqX⟩ := info.mp hX
    have uA := union_subset tA xA
    have upper : ((T ∩ X).biUnion N).card ≤ (T.biUnion N ∩ X.biUnion N).card :=
      card_le_card (subset_inter (biUnion_subset_biUnion_of_subset_left N inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left N inter_subset_right))
    have lower := hA (T ∩ X) (inter_subset_left.trans tA)
    have sumR := card_union_add_card_inter (T.biUnion N) (X.biUnion N)
    have sumL := card_union_add_card_inter T X
    have uni : (T ∪ X).biUnion N = T.biUnion N ∪ X.biUnion N := by
      ext z
      simp only [mem_biUnion,mem_union]
      grind
    have both := hA (T ∪ X) uA
    have same : ((T ∪ X).biUnion N).card = (T ∪ X).card := by rw [uni] at both ⊢; omega
    have eq := eq_of_subset_of_card_le (subset_union_left : T ⊆ T ∪ X)
      (maximal _ (info.mpr ⟨uA,same⟩))
    exact eq.symm ▸ (subset_union_right : X ⊆ T ∪ X)
  by_contra! fail
  have blocked {e} (he : e ∈ B \ A) : N e ⊆ T.biUnion N := by
    have bad := fail e he
    simp only [HasSuccessorMatching,not_forall,not_le] at bad
    obtain ⟨Y,sub,lt⟩ := bad
    let X := Y.erase e
    have xA : X ⊆ A := fun z hz ↦ (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left
      (mem_erase.mp hz).1
    have hit : e ∈ Y := by
      by_contra out
      exact lt.not_ge (hA Y (by simpa [X,erase_eq_of_notMem out] using xA))
    have small := hA X xA
    have eqY : insert e X = Y := insert_erase hit
    have sy : Y.card = X.card + 1 := by
      calc
        _ = (insert e X).card := congrArg Finset.card eqY.symm
        _ = _ := card_insert_of_notMem (notMem_erase e Y)
    have xy : X.biUnion N ⊆ Y.biUnion N := biUnion_subset_biUnion_of_subset_left N (erase_subset e Y)
    have le := card_le_card xy
    have same := eq_of_subset_of_card_le xy (by omega)
    have tightX := contains (info.mpr ⟨xA,by omega⟩)
    exact (subset_biUnion_of_mem N hit).trans (same ▸ biUnion_subset_biUnion_of_subset_left N tightX)
  let U := B \ (A \ T)
  have bound := hB U sdiff_subset
  have sub : U.biUnion N ⊆ T.biUnion N := by
    apply biUnion_subset.mpr
    intro x hx
    obtain ⟨inB,out⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ T
    · exact subset_biUnion_of_mem N h
    · exact blocked (mem_sdiff.mpr ⟨inB,fun ha ↦ out (mem_sdiff.mpr ⟨ha,h⟩)⟩)
  have upper := card_le_card sub
  have room := card_sdiff_add_card_eq_card tA
  have total : B.card ≤ U.card + (A \ T).card := card_le_card_sdiff_add_card
  omega

/-- The mandatory internal vertices and the optional source positions use
one common set of successor slots. Tagging the two sorts keeps the sources
independently selectable. -/
def MatchablePorts {L R P : Type*} [DecidableEq R] (H : Finset L)
    (N : L ⊕ P → Finset R) (A : Finset P) : Prop :=
  HasSuccessorMatching N (H.disjSum A)

theorem matchablePorts_augment {L R P : Type*} [DecidableEq P] [DecidableEq R]
    (H : Finset L) (N : L ⊕ P → Finset R) {A B : Finset P}
    (hA : MatchablePorts H N A) (hB : MatchablePorts H N B) (size : A.card < B.card) :
    ∃ e ∈ B \ A, MatchablePorts H N (insert e A) := by
  classical
  obtain ⟨e,he,ext⟩ := successorMatching_augment N hA hB (by simpa using size)
  rcases e with x | i
  · simp at he
  · refine ⟨i,by simpa using he,?_⟩
    have eq : H.disjSum (insert i A) = insert (Sum.inr i) (H.disjSum A) := by
      ext z
      cases z <;> simp
    rw [MatchablePorts,eq]
    exact ext

/-- A single finite matching network suffices. The three starting
positions need not be supplied in cyclic order and no independent-set
exchange hypothesis remains in this reduction. -/
theorem hasEscapeArcs_of_successor_network {V L R : Type*} [DecidableEq V] [DecidableEq R]
    (G : SimpleGraph V) [LocallyFinite G] {D : ℕ} {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (H : Finset L) (N : L ⊕ Fin c.length → Finset R)
    (single : ∀ i, MatchablePorts H N {i})
    (rank : ∃ B, MatchablePorts H N B ∧ 3 ≤ B.card)
    (escape : ∀ i j, i < j → InPortTriple (MatchablePorts H N) i j →
      SimultaneousEscape G D c.support.toFinset (c.getVert i.val) (c.getVert j.val)) :
    HasEscapeArcs G D := by
  classical
  obtain ⟨B,hB,size⟩ := rank
  obtain ⟨T,sub,three⟩ := le_card_iff_exists_subset_card.mp size
  let f := T.orderEmbOfFin three
  have sorted : ({f 0,f 1,f 2} : Finset _) ⊆ B := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> exact sub (T.orderEmbOfFin_mem three _)
  have hT : MatchablePorts H N {f 0,f 1,f 2} := by
    intro X hX
    apply hB X
    intro z hz
    have mem := hX hz
    cases z with
    | inl x => simpa using mem
    | inr x => exact inr_mem_disjSum.mpr (sorted (inr_mem_disjSum.mp mem))
  exact hasEscapeArcs_of_port_augmentation G c hc _ single (matchablePorts_augment H N)
    (f.strictMono (by decide : (0 : Fin 3) < 1)) (f.strictMono (by decide : (1 : Fin 3) < 2))
    hT escape

end Erdos64.ExpanderExactCycles
