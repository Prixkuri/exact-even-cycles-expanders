import Erdos64.FixedGirthLiveChains

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k R : ℕ}

/-- Symmetric distance test for the connector's first growth phase.
The walk witnessing an intersection can be reversed in the full graph. -/
theorem seed_ball_avoids (D S Y : Finset V) (gap : ℕ)
    (far : Disjoint S (regionBall G Finset.univ Y gap)) :
    Disjoint (regionBall G D S gap) Y := by
  apply Finset.disjoint_left.mpr
  intro x hit hy
  have all := regionBall_mono_allowed G (Finset.subset_univ D) S gap hit
  let t : ↥(Finset.univ : Finset V) := ⟨x,Finset.mem_univ _⟩
  obtain ⟨s,hs,p,len⟩ := walk_to_regionBall G Finset.univ S gap t all
  have start : t.val ∈ regionBall G Finset.univ Y 0 := Finset.mem_inter.mpr ⟨hy,t.property⟩
  have reached := regionBall_follow_walk G Finset.univ Y p.reverse 0 start
  exact Finset.disjoint_left.mp far hs (regionBall_mono G _ _ len (by simpa using reached))

theorem regionBall_mono_seeds (D : Finset V) {S T : Finset V} (sub : S ⊆ T) (n : ℕ) :
    regionBall G D S n ⊆ regionBall G D T n := by
  intro x hx
  let x' : ↥D := ⟨x,regionBall_subset G D S n hx⟩
  obtain ⟨v,hv,p,len⟩ := walk_to_regionBall G D S n x' hx
  have start : v.val ∈ regionBall G D T 0 := Finset.mem_inter.mpr ⟨sub hv,v.property⟩
  exact regionBall_mono G _ _ len (by simpa using regionBall_follow_walk G D T p 0 start)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Every newly supplied double reservoir starts a live singleton chain;
its core size is charged only for the two routes and not for the two
full reservoirs. -/
theorem ReservoirPair.initial_charge {H : Finset V} {l d M : ℕ}
    (B : ReservoirPair G H k R l (l+d) M) :
    B.liveChain.core.card ≤ 2*M+2*l+d+2 ∧
    2*B.liveChain.base+B.liveChain.steps.sum ≤ 2*M+2*l+d := by
  have size (p : G.Walk B.left.val B.right.val) (hp : p.IsPath) :
      p.support.toFinset.card = p.length+1 := by rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]
  have cost := Finset.card_union_le B.route₁.support.toFinset B.route₂.support.toFinset
  rw [size _ B.simple₁,size _ B.simple₂,B.length₁,B.length₂] at cost
  have := B.extra_le
  constructor
  · change (B.route₁.support.toFinset ∪ B.route₂.support.toFinset).card ≤ _; omega
  · change 2*(B.extra+l)+[d].sum ≤ _
    simp; omega

/-- Run the first-crossing induction on actual live chains. A protected
set W is given to the fresh-component theorem only while its cardinality
is within the uniform budget. The graph connector is constructed anew at
each iteration. -/
theorem grow_live_chain [Nonempty V] (Z₀ Y : Finset V) (b j h threshold cost budget : ℕ)
    (K : ℝ) (hb : 0 < b) (hK : 1 ≤ K) :
    let H : Finset V := Finset.univ
    let s := scale H.card
    let gap := 1000*b*j*(j+2)
    let bridge := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+4*R
    let stride := 2*bridge+cost
    let charge := bridge+cost
    2000*K*b ≤ s → s^40 ≤ k → s^44 ≤ (2:ℝ)^j → H.card < 2*2^h →
    cost < threshold →
    Z₀.card+Y.card+2*k+cost+threshold*charge ≤ budget →
    ((Z₀.card+2*cost+threshold*charge : ℕ) : ℝ) ≤ K*s^12 →
    ((Z₀.card+2*cost+threshold*charge+Y.card : ℕ) : ℝ) ≤ K*s^40 →
    (∀ S ⊆ H, S.Nonempty → S.card < 2^j →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/s^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ W : Finset V, W.card ≤ budget → ∃ B : LiveChain G k R,
      Disjoint B.vertices (regionBall G H W gap) ∧ B.core.card ≤ cost ∧
      2*B.base+B.steps.sum ≤ cost ∧ ∃ d, B.steps = [d] ∧ (d=1 ∨ d=2 ∨ d=4)) →
    ∃ C : LiveChain G k R, ∃ n : ℕ, 0 < n ∧ n < threshold+1 ∧ C.steps.length = n+1 ∧
      (∀ d ∈ C.steps, d=1 ∨ d=2 ∨ d=4) ∧ threshold ≤ 2*C.base+C.steps.sum ∧
      2*C.base+C.steps.sum < threshold+stride ∧ threshold ≤ cost+n*stride ∧
      C.core.card ≤ cost+n*charge ∧ Disjoint C.vertices (Z₀ ∪ Y) ∧
      Disjoint (C.left.verts ∪ C.right.verts) (regionBall G H Y gap) ∧
      Disjoint C.right.verts (regionBall G H C.left.verts gap) := by
  intro H s gap bridge stride charge large ksize target depth below room smallCost totalCost localExp globalExp fresh
  let fixed := Z₀ ∪ Y
  have incl (W : Finset V) : W ⊆ regionBall G H W gap := by
    have eq : regionBall G H W 0 = W := Finset.inter_eq_left.mpr (Finset.subset_univ W)
    exact eq.ge.trans (regionBall_mono G _ _ (Nat.zero_le _))
  have fixedSize : fixed.card ≤ Z₀.card+Y.card := Finset.card_union_le ..
  obtain ⟨A,off,seedCost,seedMid,d₀,single,unit⟩ := fresh fixed (by omega)
  let valid (C : LiveChain G k R) := Disjoint C.vertices fixed ∧
    Disjoint (C.left.verts ∪ C.right.verts) (regionBall G H Y gap) ∧
    ∀ d ∈ C.steps, d=1 ∨ d=2 ∨ d=4
  let built (n mid z : ℕ) := ∃ C : LiveChain G k R, C.steps.length = n+1 ∧
    mid = 2*C.base+C.steps.sum ∧ z = C.core.card ∧ valid C ∧
    (0 < n → Disjoint C.right.verts (regionBall G H C.left.verts gap))
  have start : built 0 (2*A.base+A.steps.sum) A.core.card := by
    refine ⟨A,by simp [single],rfl,rfl,⟨off.mono_right (incl _),off.mono Finset.subset_union_left
      (regionBall_mono_seeds _ (Finset.subset_union_right : Y ⊆ fixed) _),?_⟩,by simp⟩
    intro d hd; simpa [show d = d₀ by simpa [single] using hd] using unit
  have extend (n mid z) (state : built n mid z) (low : mid < threshold)
      (progress : 2*A.base+A.steps.sum+n ≤ mid) (spent : z ≤ A.core.card+n*charge) :
      ∃ mid' z', built (n+1) mid' z' ∧ mid < mid' ∧ mid' ≤ mid+stride ∧ z' ≤ z+charge := by
    obtain ⟨C,count,rfl,rfl,⟨clean,away,steps⟩,_⟩ := state
    let W := fixed ∪ C.vertices
    have budgetN := Nat.mul_le_mul_right charge (show n ≤ threshold by omega)
    have cv := C.vertices_card
    obtain ⟨B,remote,bc,bm,d,one,ok⟩ := fresh W (by have := Finset.card_union_le fixed C.vertices; dsimp [W]; omega)
    have offW := remote.mono_right (incl W)
    have far := remote.mono_right (regionBall_mono_seeds H (Finset.subset_union_right : C.vertices ⊆ W) gap)
    have independent := (offW.mono_right (Finset.subset_union_right : C.vertices ⊆ W)).symm
    have byY := remote.mono Finset.subset_union_left (regionBall_mono_seeds H
      ((Finset.subset_union_right : Y ⊆ fixed).trans (Finset.subset_union_left : fixed ⊆ W)) gap)
    let Z := Z₀ ∪ (C.core ∪ B.core)
    have ca : Z.card ≤ Z₀.card+2*cost+threshold*charge := by
      have h₁ := Finset.card_union_le Z₀ (C.core ∪ B.core)
      have h₂ := Finset.card_union_le C.core B.core
      dsimp [Z]; omega
    have cz := Finset.card_union_le Z Y
    obtain ⟨D,left,right,choices,⟨t,tl,base,dc⟩,sub⟩ := C.join_in_expander B H Z Y b j h K hb hK
      Finset.univ_nonempty large (le_trans (by exact_mod_cast ca) smallCost)
      (le_trans (by exact_mod_cast (cz.trans (Nat.add_le_add_right ca Y.card))) totalCost)
      target ksize Finset.subset_union_right independent (Finset.subset_univ _) (by
        intro F mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · exact seed_ball_avoids _ _ _ _ away
        · exact seed_ball_avoids _ _ _ _ byY) localExp globalExp depth
    have newClean : Disjoint D.vertices fixed := by
      apply Finset.disjoint_left.mpr
      intro x hx used
      rcases Finset.mem_union.mp (sub hx) with old|free
      · rcases Finset.mem_union.mp old with hc|new
        · exact Finset.disjoint_left.mp clean hc used
        · exact Finset.disjoint_left.mp offW new (Finset.mem_union_left _ used)
      · apply (Finset.mem_sdiff.mp free).2
        rcases Finset.mem_union.mp used with hz|hy
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
        · exact Finset.mem_union_right _ hy
    have newAway : Disjoint (D.left.verts ∪ D.right.verts) (regionBall G H Y gap) := by
      apply Finset.disjoint_union_left.mpr
      constructor
      · rcases left with eq|eq <;> rw [eq]
        · exact away.mono_left Finset.subset_union_left
        · exact away.mono_left Finset.subset_union_right
      · rcases right with eq|eq <;> rw [eq]
        · exact byY.mono_left Finset.subset_union_left
        · exact byY.mono_left Finset.subset_union_right
    have sep := C.remaining_ends_separated B D H gap left right far
    have simpleSteps : ∀ x ∈ D.steps, x=1 ∨ x=2 ∨ x=4 := by
      intro x hx
      rw [choices,one,List.mem_append,List.mem_singleton] at hx
      exact hx.elim (steps x) (fun eq => eq ▸ ok)
    have newState : built (n+1) (2*D.base+D.steps.sum) D.core.card :=
      ⟨D,by simp [choices,one,count],rfl,rfl,⟨newClean,newAway,simpleSteps⟩,fun _ => sep⟩
    refine ⟨_,_,newState,?_,?_,?_⟩
    · simp [base,choices,one]; omega
    · rw [base,choices,List.sum_append]; change t ≤ bridge at tl; dsimp [stride]; omega
    · change t ≤ bridge at tl; dsimp [charge]; omega
  obtain ⟨n,mid,z,⟨C,count,rfl,rfl,⟨safe,away,steps⟩,sep⟩,pos,lim,minMid,maxMid,hit,spent⟩ :=
    first_chain_crossing built _ _ threshold stride charge start (seedMid.trans_lt below) extend
  exact ⟨C,n,pos,by omega,count,steps,minMid,maxMid,by omega,by omega,safe,away,sep pos⟩

/-- Discharge the uniform fresh-chain hypothesis from the Section III/IV
construction. All eligible W share one order threshold and one charge. -/
theorem fresh_live_chains (b : ℕ) : ∃ g : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (gap K h m R k deletion available : ℕ),
    let P := exitDepth b K
    let M := P+1000*b*m*(m+2)
    let charge := 2*M+K+2
    let radius := gap+(M+K+2*R)
    g ≤ G.girth → 0 < k → k ≤ 2^h → P+1000*b*h*(h+2) ≤ R →
    (K+1)*(b+1)^(4*R) < 2^m → available*(b+1)^(radius+2*(Nat.log 2 K+1)*(2*P)) ≤ deletion →
    (∀ X : Finset V, X.card ≤ deletion → ∃ t ≤ K,
      HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t) →
    (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
    (∀ S : Finset V, S.Nonempty → S.card < 2^(max (Nat.clog 2 ((K+2)^3)) (max m h)) →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
    (∀ {u : V} (t : G.Walk u u) [NeZero t.length], t.IsCycle → 6 ≤ t.length →
      ∃ B : Finset (ZMod t.length), (∀ x ∈ B, 3 ≤ G.degree (t.getVert x.val)) ∧
        49*t.length ≤ 100*B.card ∧ ∀ x : ZMod t.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
    ∀ W : Finset V, W.card ≤ available → ∃ B : LiveChain G k R,
      Disjoint B.vertices (regionBall G Finset.univ W gap) ∧ B.core.card ≤ charge ∧
      2*B.base+B.steps.sum ≤ charge ∧ ∃ d, B.steps = [d] ∧ (d=1 ∨ d=2 ∨ d=4) := by
  obtain ⟨g,build⟩ := fresh_pair_after_deletions b
  refine ⟨g,?_⟩
  intro V _ _ G _ gap K h m R k deletion available P M charge radius girth pos target time pass room short deg expand marks W size
  obtain ⟨ℓ,le,l,d,ok,span,B,far⟩ := build G W gap K h m R k deletion girth pos target time pass
    ((Nat.mul_le_mul_right _ size).trans room) short deg expand marks
  have bound := exitDepth_mono b le
  obtain ⟨core,mid⟩ := B.initial_charge
  refine ⟨B.liveChain,far,?_,?_,d,rfl,ok⟩
  · dsimp [charge,M,P]; omega
  · dsimp [charge,M,P]; omega

end Erdos64.FixedOrdinaryGirth
