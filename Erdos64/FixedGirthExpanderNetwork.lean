import Erdos64.FixedGirthProtected

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- Build the center family and all chains in the expanding graph. A
fresh adjustable component outside each admissible exclusion set is
sufficient; no chains, centers, leads or cycle are given as input. -/
theorem power_cycle_of_fresh_components {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b j h R k threshold cost exponent : ℕ)
    (K : ℝ) (hb : 0 < b) (hK : 1 ≤ K) :
    let H := (Finset.univ : Finset V)
    let s := scale H.card
    let gap := 1000*b*j*(j+2)
    let L := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+2*R
    let bridge := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+4*R
    let stride := 2*bridge+cost
    let charge := bridge+cost
    let z := Fintype.card CenterPair*(cost+threshold*charge)
    let small := z+2*cost+threshold*charge+Fintype.card TerminalIndex*(L+1)
    let full := centerCount*k+Fintype.card CenterPair*(2*k)+Fintype.card ReservoirIndex*k
    let available := small+full+2*k
    0 < k → k ≤ 2^j → 2000*K*b ≤ s → s^40 ≤ k → s^44 ≤ (2:ℝ)^j → H.card < 2*2^h →
    (small : ℝ) ≤ K*s^12 → ((small+full : ℕ) : ℝ) ≤ K*s^40 →
    centerCount*k*(b+1)^(gap+gap) < H.card →
    cost + (stride + 2*(2*L+2*gap) + 8)*stride < threshold →
    2 ≤ exponent → 4*threshold = 2^exponent →
    (∀ x, G.degree x ≤ b) →
    (∀ S ⊆ H, S.Nonempty → S.card < 2^j →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/s^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ W : Finset V, W.card ≤ available → ∃ B : LiveChain G k R,
      Disjoint B.vertices (regionBall G H W gap) ∧ B.core.card ≤ cost ∧
      2*B.base+B.steps.sum ≤ cost ∧ ∃ d, B.steps = [d] ∧ (d=1 ∨ d=2 ∨ d=4)) →
    HasPowerCycle G := by
  classical
  intro H s gap L bridge stride charge z small full available hk fit large size target depth
    smallCost totalCost space room expMin power cap localExp globalExp fresh
  obtain ⟨family,card,good,apart⟩ := separated_center_reservoirs G H ∅ b k j gap gap centerCount
    hk cap fit le_rfl localExp (fun i hi => by
      simpa using (Nat.mul_le_mul_right ((b+1)^(gap+gap)) (Nat.mul_le_mul_right k hi.le)).trans_lt space)
  let e : CenterIndex ≃ ↥family := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let A := fun i => (e i).val
  have asize (i) : (A i).card = k := (good _ (e i).property).2.1
  have far (i j : CenterIndex) (ne : i ≠ j) : Disjoint (A i) (regionBall G H (A j) gap) := by
    apply Finset.disjoint_left.mpr
    intro x hx hit
    let v : ↥H := ⟨x,Finset.mem_univ _⟩
    obtain ⟨u,hu,p,len⟩ := walk_to_regionBall G H _ gap v hit
    exact (not_lt_of_ge len) (apart _ (e j).property _ (e i).property
      (fun eq => ne (e.injective (Subtype.ext eq.symm))) u v hu hx p)
  have diameter (i : CenterIndex) (u v : ↥(A i)) :
      ∃ p : (G.induce (A i : Set V)).Walk u v, p.length ≤ 2*gap := by
    obtain ⟨p,_,len⟩ := (good _ (e i).property).2.2.2 u v
    exact ⟨p,len⟩
  let centers := Finset.univ.biUnion A
  have count : centers.card ≤ centerCount*k := by
    calc
      _ ≤ ∑ i : CenterIndex, (A i).card := Finset.card_biUnion_le
      _ = _ := by simp [asize,CenterIndex]
  have boundSmall {n : ℕ} (hn : n ≤ small) : (n : ℝ) ≤ K*s^12 :=
    le_trans (by exact_mod_cast hn) smallCost
  have boundTotal {n : ℕ} (hn : n ≤ small+full) : (n : ℝ) ≤ K*s^40 :=
    le_trans (by exact_mod_cast hn) totalCost
  obtain ⟨C,finished,packed⟩ := chain_family_in_expander CenterPair centers b j h threshold cost
    available K hb hK large size target depth (by omega)
    (show z + (centers.card+Fintype.card CenterPair*(2*k)) + 2*k + cost + threshold*charge ≤
        available by dsimp [available,small,full]; omega)
    (boundSmall (show z+2*cost+threshold*charge ≤ small by dsimp [small]; omega))
    (boundTotal (show z+2*cost+threshold*charge+(centers.card+Fintype.card CenterPair*(2*k)) ≤
        small+full by dsimp [small,full]; omega)) localExp globalExp fresh
  exact power_cycle_of_packed_network A C b j h threshold cost stride charge (2*gap) exponent K hb hK
    large target size depth (boundSmall (show z+Fintype.card TerminalIndex*(L+1) ≤ small by
      dsimp [small]; omega)) (boundTotal (show z+Fintype.card TerminalIndex*(L+1)+
        Fintype.card ReservoirIndex*k ≤ small+full by dsimp [small,full]; omega))
    asize far diameter finished packed localExp globalExp room expMin power

/-- Fixed-girth reduction with graph and numerical hypotheses only.
The girth threshold for fresh components depends on the degree bound,
and is chosen before any order-dependent radius or exclusion budget. -/
theorem power_cycle_of_robust_short_cycles (b : ℕ) (hb : 0 < b) :
    ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (j h r m R k cutoff threshold exponent deletion : ℕ) (K : ℝ),
    let H := (Finset.univ : Finset V)
    let s := scale H.card
    let P := exitDepth b cutoff
    let M := P+1000*b*m*(m+2)
    let cost := 2*M+cutoff+2
    let gap := 1000*b*j*(j+2)
    let L := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+2*R
    let bridge := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+4*R
    let stride := 2*bridge+cost
    let charge := bridge+cost
    let small := Fintype.card CenterPair*(cost+threshold*charge)+2*cost+threshold*charge+
      Fintype.card TerminalIndex*(L+1)
    let full := centerCount*k+Fintype.card CenterPair*(2*k)+Fintype.card ReservoirIndex*k
    let available := small+full+2*k
    let radius := gap+(M+cutoff+2*R)
    let q := max (Nat.clog 2 ((cutoff+2)^3)) (max m r)
    g ≤ G.girth → 1 ≤ K → 0 < k → k ≤ 2^j → k ≤ 2^r →
    P+1000*b*r*(r+2) ≤ R → (cutoff+1)*(b+1)^(4*R) < 2^m →
    available*(b+1)^(radius+2*(Nat.log 2 cutoff+1)*(2*P)) ≤ deletion →
    2000*K*b ≤ s → s^40 ≤ k → s^44 ≤ (2:ℝ)^j → H.card < 2*2^h →
    (small : ℝ) ≤ K*s^12 → ((small+full : ℕ) : ℝ) ≤ K*s^40 →
    centerCount*k*(b+1)^(gap+gap) < H.card →
    cost + (stride + 2*(2*L+2*gap) + 8)*stride < threshold →
    2 ≤ exponent → 4*threshold = 2^exponent →
    (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
    (∀ S : Finset V, S.Nonempty → S.card < 2^(max j q) →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/s^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ X : Finset V, X.card ≤ deletion → ∃ t ≤ cutoff, HasCycleLength (G.induce ((H \ X : Finset V) : Set V)) t) →
    (∀ {u : V} (t : G.Walk u u) [NeZero t.length], t.IsCycle → 6 ≤ t.length →
      ∃ B : Finset (ZMod t.length), (∀ x ∈ B, 3 ≤ G.degree (t.getVert x.val)) ∧
        49*t.length ≤ 100*B.card ∧ ∀ x : ZMod t.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
    HasPowerCycle G := by
  obtain ⟨g,fresh⟩ := fresh_live_chains b
  refine ⟨g,?_⟩
  intro V _ _ _ G _ j h r m R k cutoff threshold exponent deletion K H s P M cost gap L bridge
    stride charge small full available radius q girth hK pos fitJ fitR depthR spaceR exclusion
    large size target depth smallCost totalCost space room expMin power degree localExp globalExp short marks
  have localAt (a : ℕ) (ha : a ≤ max j q) (S : Finset V) (non : S.Nonempty) (lim : S.card < 2^a) :=
    localExp S non (lim.trans_le (Nat.pow_le_pow_right (by decide) ha))
  exact power_cycle_of_fresh_components G b j h R k threshold cost exponent K hb hK pos fitJ large
    size target depth smallCost totalCost space room expMin power (fun x => (degree x).2)
    (fun S _ => localAt j (le_max_left ..) S) globalExp
    (fresh G gap cutoff r m R k deletion available girth pos fitR depthR spaceR exclusion short
      degree (localAt q (le_max_right ..)) marks)

end Erdos64.FixedOrdinaryGirth
