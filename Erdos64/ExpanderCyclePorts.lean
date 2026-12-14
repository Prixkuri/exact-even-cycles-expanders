import Erdos64.ExpanderPortSamples
import Erdos64.ExpanderSampleTimes

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical
open private TipChoice TipEvent GoodTips exists_escape_of_tip_events transfer_good_tips from
  Erdos64.ExpanderSampleTimes
open private finite_rootedBall edist_le_of_lazyTrace from Erdos64.ExpanderEscapeArcs
open private sampleMean_mono_valid related_start from Erdos64.ExpanderSampleRoutes

universe uV

variable {V : Type uV} (G : SimpleGraph V) [LocallyFinite G] [DecidableEq V]

omit [LocallyFinite G] in
private theorem routed_port_tip {K : Finset V} {x y : V} (hx : x ∈ K) (hy : y ∈ K)
    {ss : List (List V)} {k L : ℕ}
    (route : RoutedExits G x y (K \ {x,y}) k L ss)
    (safe : ∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ K)
    (early : ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
      xs[s]? = some z ∧ ys[t]? = some z)) :
    let T := K ∪ (ss.map (List.take (k+2))).flatten.toFinset
    ∃ u ∈ T, ∃ v ∈ T, ∃ m ≤ L, ∃ n ≤ L, GoodTips G K x y (T,u,v,m,n) ∧
      TipEvent (T,u,v,m,n) ss := by
  classical
  have eq : insert x (insert y (K \ {x,y})) = K := by
    ext z
    by_cases a : z = x <;> by_cases b : z = y <;> simp_all
  obtain ⟨xs,hxs,ys,hys,ne,m,hm,n,hn,u,v,one,two,⟨p,q,hp,hq,sep,out,inside⟩,ok⟩ :=
    route.exists_safe_tails (eq.symm ▸ safe) early
  rw [eq] at inside ok
  refine ⟨u,inside u (Or.inl p.end_mem_support),v,inside v (Or.inr q.end_mem_support),
    m,hm,n,hn,⟨subset_union_left,p,q,?_,?_,sep,inside⟩,xs,hxs,ys,hys,ne,one,two,ok⟩
  · intro z hz inK
    have mem := List.mem_of_mem_tail hz
    apply out z (Or.inl mem) (mem_sdiff.mpr ⟨inK,?_⟩)
    have nd := hp.support_nodup
    rw [p.support_eq_cons] at nd
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact (List.nodup_cons.mp nd).1 hz
    · exact disjoint_left.mp sep (List.mem_toFinset.mpr mem)
        (List.mem_toFinset.mpr (mem_singleton.mp h ▸ q.start_mem_support))
  · intro z hz inK
    have mem := List.mem_of_mem_tail hz
    apply out z (Or.inr mem) (mem_sdiff.mpr ⟨inK,?_⟩)
    have nd := hq.support_nodup
    rw [q.support_eq_cons] at nd
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact disjoint_left.mp sep (List.mem_toFinset.mpr p.start_mem_support) (List.mem_toFinset.mpr mem)
    · exact (List.nodup_cons.mp nd).1 (mem_singleton.mp h ▸ hz)

/-- The no-finite-two-cut branch of the escape-arc theorem, from the
original graph, degree, cycle and heat hypotheses. -/
theorem hasEscapeArcs_of_noFiniteShore_two_of_tail_control (conn : G.Connected) (cuts : NoFiniteShore G 2)
    {D : ℕ} (dpos : 0 < D) (degrees : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ D)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle) (control : WalkTailControl G D) : HasEscapeArcs G D := by
  classical
  have cap v := (degrees v).2
  obtain ⟨u,c,hc,_,each,esc⟩ := exists_cycle_single_escape_of_tail_control G conn cuts
    (fun v ↦ (degrees v).1) cyc control
  let root : Fin c.length ↪ V := ⟨fun i ↦ c.getVert i.val,fun i j h ↦ Fin.ext
    (hc.getVert_injOn' (by change i.val ≤ c.length-1; have := i.isLt; omega)
      (by change j.val ≤ c.length-1; have := j.isLt; omega) h)⟩
  let K := univ.map root
  have eqK : K = c.support.toFinset := by
    ext z
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact List.mem_toFinset.mpr (c.getVert_mem_support _)
    · intro h
      obtain ⟨t,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp h)
      rcases le.lt_or_eq with h | rfl
      · exact mem_map.mpr ⟨⟨t,h⟩,mem_univ _,rfl⟩
      · have size := hc.three_le_length
        exact mem_map.mpr ⟨⟨0,by omega⟩,mem_univ _,by simp [root]⟩
  obtain ⟨rs,roots,k,L,kl,ε,pos,good⟩ := positive_common_port_network_of_tail_control G root dpos cap control
    (by change ∀ r ∈ K, _; rw [eqK]; simpa [K,eqK] using each)
    (by simpa only [← eqK] using esc)
  let ball (r : V) := (finite_rootedBall G r (k+1)).toFinset
  let F := K ∪ K.biUnion ball
  let times := range (L+1)
  let I := (F.powerset ×ˢ F ×ˢ F ×ˢ times ×ˢ times).filter
    (fun t : TipChoice V ↦ ¬ SimultaneousEscape G D t.1 t.2.1 t.2.2.1)
  have bounded (t) (ht : t ∈ I) : t.2.2.2.1 ≤ L ∧ t.2.2.2.2 ≤ L := by
    have mem := (mem_filter.mp ht).1
    simp only [mem_product,times,mem_range] at mem
    omega
  by_contra fail
  suffices lower : ∀ h, ε ≤ sampleMean G D (L+h) rs (fun ss ↦ eventIndicator (∃ t ∈ I, TipEvent t ss)) by
    obtain ⟨t,ht,escape⟩ := exists_escape_of_tip_events G dpos cap rs I L bounded pos lower
    exact (mem_filter.mp ht).2 escape
  intro h
  apply (good (L+h) (by omega)).trans
  apply sampleMean_mono_valid G dpos cap
  intro ss aligned
  unfold eventIndicator
  split
  · rename_i success
    obtain ⟨safe,early,cut,single,rank,routes⟩ := success
    let ps := ss.map fun xs ↦ xs.take (cut xs+1)
    let H := ps.flatten.toFinset \ (K ∪ (ps.filterMap List.getLast?).toFinset)
    let N := portNetworkOptions (sampleGraph G ps) ps.flatten.toFinset root
    have bad : ∃ i j, i < j ∧ InPortTriple (MatchablePorts H N) i j ∧
        ¬ SimultaneousEscape G D K (root i) (root j) := by
      by_contra! all
      apply fail (hasEscapeArcs_of_successor_network G c hc H N single rank ?_)
      intro i j lt pair
      exact eqK ▸ all i j lt pair
    obtain ⟨i,j,lt,pair,no⟩ := bad
    have memK (a : Fin c.length) : root a ∈ K := mem_map.mpr ⟨a,mem_univ _,rfl⟩
    obtain ⟨a,ha,b,hb,m,hm,n,hn',ok,yes⟩ := routed_port_tip G (memK i) (memK j)
      (routes i j lt.ne pair) safe early
    let T := K ∪ (ss.map (List.take (k+2))).flatten.toFinset
    have sub : T ⊆ F := by
      intro z hz
      rcases mem_union.mp hz with old | mem
      · exact mem_union_left _ old
      obtain ⟨pr,hpr,hz⟩ := List.mem_flatten.mp (List.mem_toFinset.mp mem)
      obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hpr
      obtain ⟨t,hit⟩ := List.mem_iff_getElem?.mp hz
      have small := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).1 (List.length_take_le ..)
      rw [List.getElem?_take_of_lt small] at hit
      obtain ⟨r,hr,head,_,chain⟩ := related_start aligned hxs
      have dist : G.edist r z ≤ (k+1 : ℕ) := (edist_le_of_lazyTrace head chain hit).trans
        (by exact_mod_cast Nat.le_of_lt_succ small)
      exact mem_union_right _ (mem_biUnion.mpr ⟨r,roots r hr,by simpa [ball,rootedBall] using dist⟩)
    have member : (T,a,b,m,n) ∈ I := mem_filter.mpr ⟨by
      simp [mem_powerset,sub,sub ha,sub hb,times,Nat.lt_succ_of_le hm,Nat.lt_succ_of_le hn'],
      fun escape ↦ no (transfer_good_tips G dpos cap ok escape)⟩
    rw [if_pos ⟨_,member,yes⟩]
  · split <;> norm_num

theorem hasEscapeArcs_of_noFiniteShore_two (conn : G.Connected) (cuts : NoFiniteShore G 2)
    {D : ℕ} (dpos : 0 < D) (degrees : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ D)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) : HasEscapeArcs G D :=
  hasEscapeArcs_of_noFiniteShore_two_of_tail_control G conn cuts dpos degrees cyc
    (WalkTailControl.of_geometric G conn dpos (fun v ↦ (degrees v).2) hn hlt heat)

/-- The finite rooted path input used by the paper (two admissible
paths). Only the connectivity tests use the extra root edge. -/
def FiniteRootedTwoPathTarget.{w} : Prop :=
  ∀ (U : Type w) [Fintype U] (A : SimpleGraph U) [DecidableRel A.Adj] (x y : U), x ≠ y →
    3 ≤ Nat.card U → (A ⊔ SimpleGraph.edge x y).Connected →
    (∀ z, ((A ⊔ SimpleGraph.edge x y).induce {z}ᶜ).Connected) →
    (∀ a, a ≠ x → a ≠ y → 3 ≤ A.degree a) →
    ∃ p q : A.Walk x y, p.IsPath ∧ q.IsPath ∧ 2 ≤ p.length ∧
      (q.length = p.length+1 ∨ q.length = p.length+2)

omit [DecidableEq V] in
/-- Both shore cases use the same three walk tail estimates. -/
theorem hasEscapeArcs_of_tail_control_of_finite_rooted_two_paths [Infinite V]
    {D : ℕ} (paths : FiniteRootedTwoPathTarget.{uV})
    (conn : G.Connected) (degrees : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ D)
    (cyc : ∃ v, ∃ c : G.Walk v v, c.IsCycle) (noOne : NoFiniteShore G 1)
    (control : WalkTailControl G D) : HasEscapeArcs G D := by
  classical
  obtain ⟨v,c,hc⟩ := cyc
  have dpos : 0 < D := lt_of_lt_of_le (by decide : 0 < 3)
    ((degrees v).1.trans (degrees v).2)
  by_cases noTwo : NoFiniteShore G 2
  · exact hasEscapeArcs_of_noFiniteShore_two_of_tail_control G conn noTwo dpos degrees ⟨v,c,hc⟩ control
  obtain ⟨B,x,y,shore⟩ := exists_twoVertexShore_of_not_noFiniteShore_two noOne noTwo
  let F := insert x (insert y B)
  letI : Fintype (F : Set V) := inferInstanceAs (Fintype ↥F)
  let A := G.induce (F : Set V)
  let a : (F : Set V) := ⟨x,by simp [F]⟩
  let b : (F : Set V) := ⟨y,by simp [F]⟩
  obtain ⟨size,hconn,del⟩ := shore.completion_twoConnected noOne
  obtain ⟨p,q,hp,hq,_,len⟩ := paths _ A a b
    (fun h ↦ shore.roots_ne (congrArg Subtype.val h)) size hconn del (fun z ha hb ↦
      shore.min_degree_three (fun t ↦ (degrees t).1) z (fun h ↦ ha (Subtype.ext h))
        (fun h ↦ hb (Subtype.ext h)))
  have esc := shore.simultaneousEscape_of_tail_control G noOne dpos (fun t ↦ (degrees t).2) control
  rcases len with len | len
  · exact hasEscapeArcs_of_induced_paths G F p q hp hq (Or.inl rfl) len esc
  · exact hasEscapeArcs_of_induced_paths G F p q hp hq (Or.inr rfl) len esc

omit [DecidableEq V] in
/-- Assembling both shore cases leaves precisely the finite rooted
two-path theorem as an explicit input to the limit escape target. -/
theorem escapeArcTarget_of_finite_rooted_two_paths [Infinite V] (D : ℕ) (ρ : ℝ)
    (paths : FiniteRootedTwoPathTarget.{uV}) : EscapeArcTarget G D ρ := by
  intro conn degrees cyc noOne pos lt heat
  obtain ⟨v, c, hc⟩ := cyc
  have dpos : 0 < D := lt_of_lt_of_le (by decide : 0 < 3) ((degrees v).1.trans (degrees v).2)
  exact hasEscapeArcs_of_tail_control_of_finite_rooted_two_paths G paths conn degrees
    ⟨v,c,hc⟩ noOne (WalkTailControl.of_geometric G conn dpos (fun t ↦ (degrees t).2) pos.le lt heat)

end Erdos64.ExpanderExactCycles
