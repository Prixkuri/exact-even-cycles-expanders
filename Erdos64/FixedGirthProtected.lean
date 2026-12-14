import Erdos64.FixedGirthFinishedNetwork

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k R : ℕ}

abbrev TerminalIndex := CenterPair × Bool
abbrev ReservoirIndex := TerminalIndex ⊕ CenterIndex

def networkReservoir (A : CenterIndex → Finset V) (C : CenterPair → LiveChain G k R) :
    ReservoirIndex → Finset V := Sum.elim (fun t => (chainTerminal C t).verts) A

/-- The two candidate reservoirs stay available. Every other terminal
and every non-target center is reserved in full. -/
noncomputable def protectedIndices (t : TerminalIndex) : Finset ReservoirIndex :=
  (Finset.univ.erase (.inl t)).erase (.inr (targetCenter t))

theorem packed_reservoir_separation (A : CenterIndex → Finset V) (C : CenterPair → LiveChain G k R)
    (gap threshold cost stride charge : ℕ)
    (finished : ∀ p, FinishedChain G (Finset.univ.biUnion A) gap threshold cost stride charge (C p))
    (between : ∀ i j, i ≠ j → Disjoint (C i).ends (regionBall G Finset.univ (C j).ends gap))
    (centers : ∀ i j, i ≠ j → Disjoint (A i) (regionBall G Finset.univ (A j) gap)) :
    let B := networkReservoir A C
    ∀ i j, i ≠ j → Disjoint (B i) (regionBall G Finset.univ (B j) gap) := by
  intro B
  have incl (t : TerminalIndex) : (chainTerminal C t).verts ⊆ (C t.1).ends := by
    obtain ⟨p,b⟩ := t
    cases b
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have flip {S T : Finset V} (h : Disjoint S (regionBall G Finset.univ T gap)) :
      Disjoint T (regionBall G Finset.univ S gap) := (seed_ball_avoids Finset.univ S T gap h).symm
  have terminalCenter (t : TerminalIndex) (i : CenterIndex) :
      Disjoint (chainTerminal C t).verts (regionBall G Finset.univ (A i) gap) :=
    (finished t.1).2.2.2.2.2.1.mono (incl t) (regionBall_mono_seeds Finset.univ
      (show A i ⊆ Finset.univ.biUnion A from fun x hx => Finset.mem_biUnion.mpr ⟨i,by simp,hx⟩) gap)
  intro i j ne
  cases i with
  | inr i =>
    cases j with
    | inl j => exact flip (terminalCenter j i)
    | inr j => exact centers i j (fun h => ne (congrArg Sum.inr h))
  | inl i =>
    cases j with
    | inr j => exact terminalCenter i j
    | inl j =>
      by_cases same : i.1 = j.1
      · obtain ⟨p,a⟩ := i
        obtain ⟨q,b⟩ := j
        change p=q at same
        subst q
        have apart := (finished p).2.2.2.2.2.2
        cases a <;> cases b
        · exact (ne rfl).elim
        · exact flip apart
        · exact apart
        · exact (ne rfl).elim
      · exact (between _ _ same).mono (incl i) (regionBall_mono_seeds Finset.univ (incl j) gap)

/-- Unioning the protected reservoirs preserves the distance bound to
both candidates and costs at most one reservoir size per index. -/
theorem protected_reservoir_bounds (B : ReservoirIndex → Finset V) (gap size : ℕ)
    (bounded : ∀ i, (B i).card ≤ size)
    (apart : ∀ i j, i ≠ j → Disjoint (B i) (regionBall G Finset.univ (B j) gap))
    (t : TerminalIndex) :
    let Y := (protectedIndices t).biUnion B
    Y.card ≤ Fintype.card ReservoirIndex*size ∧
    (∀ j, t ≠ j → B (.inl j) ⊆ Y) ∧
    (∀ j, targetCenter t ≠ j → B (.inr j) ⊆ Y) ∧
    Disjoint (B (.inl t)) (regionBall G Finset.univ Y gap) ∧
    Disjoint (B (.inr (targetCenter t))) (regionBall G Finset.univ Y gap) := by
  classical
  intro Y
  have sub (i) (hi : i ∈ protectedIndices t) : B i ⊆ Y :=
    fun x hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  have far (i) (free : i ∉ protectedIndices t) : Disjoint (B i) (regionBall G Finset.univ Y gap) := by
    apply Finset.disjoint_left.mpr
    intro x hx hit
    let v : ↥(Finset.univ : Finset V) := ⟨x,Finset.mem_univ _⟩
    obtain ⟨u,hu,p,len⟩ := walk_to_regionBall G Finset.univ Y gap v hit
    obtain ⟨j,hj,uj⟩ := Finset.mem_biUnion.mp hu
    have start : u.val ∈ regionBall G Finset.univ (B j) 0 := Finset.mem_inter.mpr ⟨uj,u.property⟩
    have endpt := regionBall_follow_walk G Finset.univ (B j) p 0 start
    exact Finset.disjoint_left.mp (apart i j (fun eq => free (eq ▸ hj))) hx
      (regionBall_mono G _ _ len (by simpa using endpt))
  refine ⟨?_,fun j ne => sub _ (by simp [protectedIndices,ne.symm]),
    fun j ne => sub _ (by simp [protectedIndices,ne.symm]),far _ (by simp [protectedIndices]),
    far _ (by simp [protectedIndices])⟩
  calc
    Y.card ≤ ∑ i ∈ protectedIndices t, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ protectedIndices t, size := Finset.sum_le_sum (fun i _ => bounded i)
    _ = (protectedIndices t).card*size := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- Starting with the separated finished chains, construct all terminal
leads and close the selected ring. The deletion budgets now depend only
on the number and size of the pieces, rather than their locations. -/
theorem power_cycle_of_packed_network [Nonempty V]
    (A : CenterIndex → Finset V) (C : CenterPair → LiveChain G k R)
    (b j h threshold cost stride charge D exponent : ℕ) (K : ℝ)
    (hb : 0 < b) (hK : 1 ≤ K) :
    let H := (Finset.univ : Finset V)
    let s := scale H.card
    let gap := 1000*b*j*(j+2)
    let L := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+2*R
    let z := Fintype.card CenterPair*(cost+threshold*charge) + Fintype.card TerminalIndex*(L+1)
    2000*K*b ≤ s → s^44 ≤ (2:ℝ)^j → s^40 ≤ k → H.card < 2*2^h →
    (z : ℝ) ≤ K*s^12 → ((z + Fintype.card ReservoirIndex*k : ℕ) : ℝ) ≤ K*s^40 →
    (∀ i, (A i).card = k) →
    (∀ i j, i ≠ j → Disjoint (A i) (regionBall G H (A j) gap)) →
    (∀ i (u v : ↥(A i)), ∃ p : (G.induce (A i : Set V)).Walk u v, p.length ≤ D) →
    (∀ p, FinishedChain G (Finset.univ.biUnion A) gap threshold cost stride charge (C p)) →
    (∀ i j, i ≠ j → Disjoint (C i).vertices (C j).vertices ∧
      Disjoint (C i).ends (regionBall G H (C j).ends gap)) →
    (∀ S ⊆ H, S.Nonempty → S.card < 2^j →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/s^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    cost + (stride + 2*(2*L+D) + 8)*stride < threshold →
    2 ≤ exponent → 4*threshold = 2^exponent → HasPowerCycle G := by
  classical
  intro H s gap L z large target size depth small total sizes apart diameter fin packed localExp globalExp room hk power
  let B := networkReservoir A C
  let Y := fun t => (protectedIndices t).biUnion B
  let cores := Finset.univ.biUnion (fun i => (C i).core)
  have coreSub (i) : (C i).core ⊆ cores := fun x hx => Finset.mem_biUnion.mpr ⟨i,by simp,hx⟩
  have len (i) : (C i).core.card ≤ cost+threshold*charge := by
    obtain ⟨n,_,cap,_,_,bound⟩ := (fin i).1
    exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right charge cap) cost)
  have count : cores.card ≤ Fintype.card CenterPair*(cost+threshold*charge) := by
    calc
      _ ≤ ∑ i : CenterPair, (C i).core.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : CenterPair, (cost+threshold*charge) := Finset.sum_le_sum (fun i _ => len i)
      _ = _ := by simp
  have far := packed_reservoir_separation A C gap threshold cost stride charge fin
    (fun i j ne => (packed i j ne).2) apart
  have bounded (i : ReservoirIndex) : (B i).card ≤ k := by
    cases i with
    | inl t => exact (chainTerminal C t).size.le
    | inr j => exact (sizes j).le
  have bounds := protected_reservoir_bounds B gap k bounded far
  have seed (S : Finset V) : S ⊆ regionBall G H S gap := fun x hx =>
    regionBall_mono G H S (Nat.zero_le gap) (Finset.mem_inter.mpr ⟨hx,Finset.mem_univ _⟩)
  have zle : cores.card + Fintype.card TerminalIndex*(L+1) ≤ z := Nat.add_le_add_right count _
  have small' : ((cores.card + Fintype.card TerminalIndex*(L+1) : ℕ) : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast zle
  have total' (t) : ((cores.card + Fintype.card TerminalIndex*(L+1) + (Y t).card : ℕ) : ℝ) ≤
      ((z + Fintype.card ReservoirIndex*k : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add zle (bounds t).1
  obtain ⟨F,leads,sep⟩ := attach_center_family (chainTerminal C) (fun t => A (targetCenter t)) Y
    H cores b j h K hb hK Finset.univ_nonempty large target size depth
    (small'.trans small) (fun t => (total' t).trans total)
    (fun t => ⟨(sizes _).ge,Finset.subset_univ _,Finset.subset_univ _,
      (far (.inl t) (.inr (targetCenter t)) (by simp)).mono_right (seed _)⟩)
    (fun t => (bounds t).2.1) (fun t => (bounds t).2.2.2)
    (fun _ => Finset.subset_univ _) localExp globalExp
  exact power_cycle_of_finished_network A C H cores Y F gap threshold cost stride charge L D exponent
    fin (fun i j ne => (packed i j ne).1) coreSub (fun i j ne => (apart i j ne).mono_right (seed _))
    diameter (fun t => (bounds t).2.2.1) leads sep room hk power

end Erdos64.FixedOrdinaryGirth
