import Erdos64.FixedGirthGrowChain

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k R : ℕ}

def LiveChain.ends (C : LiveChain G k R) := C.left.verts ∪ C.right.verts

/-- The intermediate chains have not yet been connected to the center
trees. All length and separation information needed for those attachments
is retained. -/
def FinishedChain (G : SimpleGraph V) [DecidableRel G.Adj] (centers : Finset V)
    (gap threshold cost stride charge : ℕ) (C : LiveChain G k R) : Prop :=
  (∃ n, 0 < n ∧ n ≤ threshold ∧ C.steps.length = n+1 ∧ threshold ≤ cost+n*stride ∧
    C.core.card ≤ cost+n*charge) ∧
  (∀ d ∈ C.steps, d=1 ∨ d=2 ∨ d=4) ∧ threshold ≤ 2*C.base+C.steps.sum ∧
  2*C.base+C.steps.sum < threshold+stride ∧ Disjoint C.vertices centers ∧
  Disjoint C.ends (regionBall G Finset.univ centers gap) ∧
  Disjoint C.right.verts (regionBall G Finset.univ C.left.verts gap)

/-- Pack the chains for an arbitrary finite set of center pairs. The
one-chain construction is called with all previous cores in Z and all
previous live ends and center vertices in Y. -/
theorem pack_finished_chains (I : Type*) [Fintype I] (centers : Finset V)
    (gap threshold cost stride charge : ℕ)
    (build : ∀ Z Y : Finset V, Z.card ≤ Fintype.card I*(cost+threshold*charge) →
      Y.card ≤ centers.card+Fintype.card I*(2*k) → centers ⊆ Y →
      ∃ C : LiveChain G k R, FinishedChain G centers gap threshold cost stride charge C ∧
        Disjoint C.vertices (Z ∪ Y) ∧ Disjoint C.ends (regionBall G Finset.univ Y gap)) :
    ∃ C : I → LiveChain G k R,
      (∀ i, FinishedChain G centers gap threshold cost stride charge (C i)) ∧
      ∀ i j, i ≠ j → Disjoint (C i).vertices (C j).vertices ∧
        Disjoint (C i).ends (regionBall G Finset.univ (C j).ends gap) := by
  classical
  have family (n : ℕ) (cap : n ≤ Fintype.card I) :
      ∃ F : Fin n → LiveChain G k R,
        (∀ i, FinishedChain G centers gap threshold cost stride charge (F i)) ∧
        ∀ i j, i ≠ j → Disjoint (F i).vertices (F j).vertices ∧
          Disjoint (F i).ends (regionBall G Finset.univ (F j).ends gap) := by
    induction n with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨F,good,sep⟩ := ih (by omega)
      let Z := Finset.univ.biUnion (fun i => (F i).core)
      let T := Finset.univ.biUnion (fun i => (F i).ends)
      let Y := centers ∪ T
      have core (i) : (F i).core.card ≤ cost+threshold*charge := by
        obtain ⟨m,_,lim,_,_,use⟩ := (good i).1
        exact use.trans (Nat.add_le_add_left (Nat.mul_le_mul_right charge lim) cost)
      have count (q : Fin n → Finset V) (M : ℕ) (size : ∀ i, (q i).card ≤ M) :
          (Finset.univ.biUnion q).card ≤ Fintype.card I*M := by
        apply Finset.card_biUnion_le.trans
        calc
          _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => size i
          _ = n*M := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      have endSize (i) : (F i).ends.card ≤ 2*k := by
        rw [LiveChain.ends,Finset.card_union_of_disjoint (F i).apart,(F i).left.size,(F i).right.size,two_mul]
      obtain ⟨C,ok,off,remote⟩ := build Z Y (count _ _ core)
        ((Finset.card_union_le ..).trans (Nat.add_le_add_left (count _ _ endSize) _)) Finset.subset_union_left
      have both (i) : (F i).ends ⊆ Y := fun x hx => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
      have avoid (i) : Disjoint C.vertices (F i).vertices := by
        apply off.mono_right
        intro x hx
        rcases Finset.mem_union.mp hx with endpt|old
        · exact Finset.mem_union_right _ (both i endpt)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,old⟩)
      have far (i) := remote.mono_right (regionBall_mono_seeds Finset.univ (both i) gap)
      refine ⟨Fin.cons C F,Fin.cases ok good,?_⟩
      intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
        simp only [Fin.cons_zero,Fin.cons_succ]
      · exact fun ne => (ne rfl).elim
      · exact fun _ => ⟨avoid b,far b⟩
      · exact fun _ => ⟨(avoid a).symm,(seed_ball_avoids Finset.univ _ _ gap (far a)).symm⟩
      · exact fun ne => sep a b (fun eq => ne (congrArg Fin.succ eq))
  obtain ⟨F,ok,sep⟩ := family _ le_rfl
  let e := Fintype.equivFin I
  exact ⟨fun i => F (e i),fun i => ok _,fun i j ne => sep _ _ (fun eq => ne (e.injective eq))⟩

/-- Uniform global budgets suffice for all center pairs. Each earlier
pair contributes at most cost + threshold*charge core vertices and
exactly two live reservoirs; expansion is always that of the same G. -/
theorem chain_family_in_expander [Nonempty V] (I : Type*) [Fintype I] (centers : Finset V)
    (b j h threshold cost budget : ℕ) (K : ℝ) (hb : 0 < b) (hK : 1 ≤ K) :
    let H : Finset V := Finset.univ
    let s := scale H.card
    let gap := 1000*b*j*(j+2)
    let bridge := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+4*R
    let stride := 2*bridge+cost
    let charge := bridge+cost
    let zMax := Fintype.card I*(cost+threshold*charge)
    let yMax := centers.card+Fintype.card I*(2*k)
    2000*K*b ≤ s → s^40 ≤ k → s^44 ≤ (2:ℝ)^j → H.card < 2*2^h →
    cost < threshold → zMax+yMax+2*k+cost+threshold*charge ≤ budget →
    ((zMax+2*cost+threshold*charge : ℕ) : ℝ) ≤ K*s^12 →
    ((zMax+2*cost+threshold*charge+yMax : ℕ) : ℝ) ≤ K*s^40 →
    (∀ S ⊆ H, S.Nonempty → S.card < 2^j →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/s^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ W : Finset V, W.card ≤ budget → ∃ B : LiveChain G k R,
      Disjoint B.vertices (regionBall G H W gap) ∧ B.core.card ≤ cost ∧
      2*B.base+B.steps.sum ≤ cost ∧ ∃ d, B.steps = [d] ∧ (d=1 ∨ d=2 ∨ d=4)) →
    ∃ C : I → LiveChain G k R,
      (∀ i, FinishedChain G centers gap threshold cost stride charge (C i)) ∧
      ∀ i j, i ≠ j → Disjoint (C i).vertices (C j).vertices ∧
        Disjoint (C i).ends (regionBall G H (C j).ends gap) := by
  intro H s gap bridge stride charge zMax yMax large ksize target depth below budgetAll costZ costAll localExp globalExp fresh
  apply pack_finished_chains
  intro Z Y zlim ylim inY
  change Z.card ≤ zMax at zlim
  change Y.card ≤ yMax at ylim
  have room : Z.card+Y.card+2*k+cost+threshold*charge ≤ budget := by omega
  have smallZ : ((Z.card+2*cost+threshold*charge : ℕ) : ℝ) ≤ K*s^12 := le_trans (by exact_mod_cast (show Z.card+2*cost+threshold*charge ≤ zMax+2*cost+threshold*charge by omega)) costZ
  have smallAll : ((Z.card+2*cost+threshold*charge+Y.card : ℕ) : ℝ) ≤ K*s^40 := le_trans (by exact_mod_cast (show Z.card+2*cost+threshold*charge+Y.card ≤ zMax+2*cost+threshold*charge+yMax by omega)) costAll
  obtain ⟨C,n,pos,lim,count,steps,low,high,hit,used,off,remote,apart⟩ :=
    grow_live_chain Z Y b j h threshold cost budget K hb hK large ksize target depth below
      room smallZ smallAll localExp globalExp fresh
  exact ⟨C,⟨⟨n,pos,by omega,count,hit,used⟩,steps,low,high,off.mono_right (inY.trans Finset.subset_union_right),
    remote.mono_right (regionBall_mono_seeds H inY gap),apart⟩,off,remote⟩

end Erdos64.FixedOrdinaryGirth
