import Erdos64.FixedGirthLeads
import Erdos64.GraphRouting

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph HighEvenGirth
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- One oriented segment of the ring. Center turns are fixed segments
with an empty switch list. -/
structure RingSegment (G : SimpleGraph V) where
  src : V
  dst : V
  core : Finset V
  base : ℕ
  positive : 0 < base
  steps : List ℕ
  routes : AdjustableChain G src dst core base steps

def RingSegment.capacity (s : RingSegment G) :=
  s.steps.count 1 / 4 + s.steps.count 2 / 2 + s.steps.count 4

/-- A turn between distinct contacts contributes its tree distance to
the base and contributes no four-step choices. -/
def RingSegment.turn {u v : V} (p : G.Walk u v) (simple : p.IsPath) (non : 0 < p.length) :
    RingSegment G where
  src := u
  dst := v
  core := p.support.toFinset
  base := p.length
  positive := non
  steps := []
  routes := by
    intro s hs
    obtain rfl : s = [] := by simpa using hs
    exact ⟨p,simple,by simp,fun _ hx => List.mem_toFinset.mpr hx⟩

/-- Count a shared endpoint in the incoming segment only. -/
def RingSegment.owned (s : RingSegment G) : Set V := {x | x ∈ s.core ∧ x ≠ s.src}

private def RingSegment.piece (s : RingSegment G) (q : ℕ) (cap : q ≤ s.capacity) :
    RoutePiece G where
  carrier := s.owned
  starts := G.neighborSet s.src
  ends := {s.dst}
  lo := s.base + 4*q
  capacity := 0
  options n hn := by
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    obtain ⟨p,hp,len,inside⟩ := s.routes.four_step_paths q cap
    have pos : 0 < p.length := len ▸ Nat.add_pos_left s.positive _
    cases s
    dsimp only at *
    cases p with
    | nil => simp at pos
    | @cons _ w _ edge rest =>
      obtain ⟨simple,fresh⟩ := (Walk.cons_isPath_iff _ _).mp hp
      refine ⟨rest.support,rest.support_ne_nil,simple.support_nodup,rest.isChain_adj_support,
        ?_,?_,?_,?_⟩
      · intro x hx
        refine ⟨inside x (List.mem_cons_of_mem _ hx),?_⟩
        rintro rfl
        exact fresh hx
      · intro x hx
        rw [List.head?_eq_some_head rest.support_ne_nil,rest.head_support] at hx
        exact (Option.mem_some_iff.mp hx) ▸ edge
      · intro x hx
        rw [List.getLast?_eq_some_getLast rest.support_ne_nil,rest.getLast_support] at hx
        exact (Option.mem_some_iff.mp hx).symm
      · simpa [Walk.length_support] using len

omit [DecidableEq V] in
/-- All independently chosen four-step changes are realized by one
simple cycle, including the fixed turns inside the center trees. -/
theorem ring_cycle_of_choices (ss : List (RingSegment G)) (q : RingSegment G → ℕ)
    (cap : ∀ s, q s ≤ s.capacity)
    (apart : ss.Pairwise fun s t => Disjoint s.owned t.owned)
    (joins : ss.IsChain fun s t => s.dst = t.src)
    (wrap : ∀ s ∈ ss.getLast?, ∀ t ∈ ss.head?, s.dst = t.src)
    (three : 3 ≤ (ss.map fun s => s.base + 4*q s).sum) :
    HasCycleLength G (ss.map fun s => s.base + 4*q s).sum := by
  let f := fun s => RingSegment.piece s (q s) (cap s)
  have join (s t : RingSegment G) (eq : s.dst = t.src) : (f s).Joins (f t) := by
    intro x hx y hy
    change x = s.dst at hx
    change G.Adj t.src y at hy
    rwa [hx,eq]
  apply route_cycle_interval (ss.map f) ((List.pairwise_map ..).mpr apart)
    (List.isChain_map_of_isChain f join joins) _ three
  · simp [f,List.map_map,Function.comp_def,RingSegment.piece]
  · simp [f,List.map_map,Function.comp_def,RingSegment.piece]
  · intro a ha b hb
    rw [List.getLast?_map] at ha
    rw [List.head?_map] at hb
    rw [Option.mem_map] at ha hb
    obtain ⟨s,hs,rfl⟩ := ha
    obtain ⟨t,ht,rfl⟩ := hb
    exact join s t (wrap s hs t ht)

omit [DecidableEq V] in
/-- The available lengths fill the entire residue class up to the
combined grouped capacity, even for unequal capacities. -/
theorem ring_cycle_interval (ss : List (RingSegment G)) (target : ℕ)
    (apart : ss.Pairwise fun s t => Disjoint s.owned t.owned)
    (joins : ss.IsChain fun s t => s.dst = t.src)
    (wrap : ∀ s ∈ ss.getLast?, ∀ t ∈ ss.head?, s.dst = t.src)
    (three : 3 ≤ target) (lower : (ss.map RingSegment.base).sum ≤ target)
    (upper : target ≤ (ss.map RingSegment.base).sum + 4*(ss.map RingSegment.capacity).sum)
    (aligned : target % 4 = (ss.map RingSegment.base).sum % 4) : HasCycleLength G target := by
  classical
  have nd : ss.Nodup := apart.imp (by
    intro a b sep eq
    subst b
    let f := a.piece 0 (Nat.zero_le _)
    obtain ⟨xs,non,_,_,inside,_⟩ := f.options 0 (Nat.zero_le _)
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs non
    exact Set.disjoint_left.mp sep (inside x hx) (inside x hx))
  let q := (target - (ss.map RingSegment.base).sum)/4
  have size : q ≤ ∑ s ∈ ss.toFinset, s.capacity := by
    rw [List.sum_toFinset _ nd]
    change q ≤ (ss.map RingSegment.capacity).sum
    dsimp [q]
    omega
  obtain ⟨f,cap,total⟩ := allocate RingSegment.capacity ss.toFinset q size
  have len : (ss.map fun s => s.base + 4*f s).sum = target := by
    rw [← List.sum_toFinset _ nd,Finset.sum_add_distrib,← Finset.mul_sum,total,
      List.sum_toFinset _ nd]
    change (ss.map RingSegment.base).sum + 4*q = target
    dsimp [q]
    omega
  exact len ▸ ring_cycle_of_choices ss f cap apart joins wrap (len ▸ three)

/-- Charge both leads and the following center turn to the chain.
The crossing threshold measures twice the desired contribution. -/
theorem finished_chain_brackets_target {k R gap threshold cost stride charge overhead : ℕ}
    [Fintype V] [DecidableRel G.Adj] {centers : Finset V} {C : LiveChain G k R}
    (finished : FinishedChain G centers gap threshold cost stride charge C)
    (room : cost + (stride + 2*overhead + 8)*stride < threshold) :
    let width := 4*(C.steps.count 1 / 4 + C.steps.count 2 / 2 + C.steps.count 4)
    2*(C.base + overhead) ≤ threshold ∧ threshold ≤ 2*(C.base + overhead + width) := by
  obtain ⟨⟨n,_,_,steps,growth,_⟩,allowed,hit,stop,_⟩ := finished
  have many : stride + 2*overhead + 9 ≤ C.steps.length := by
    by_contra! few
    have small := Nat.mul_le_mul_right stride (show n ≤ stride + 2*overhead + 8 by omega)
    omega
  obtain ⟨short,long,count⟩ := grouped_span C.steps allowed
  dsimp only
  omega

omit [DecidableEq V] in
/-- Summing eight local brackets absorbs the leads and center turns.
The common pair/triple colors enter only through the residue of the
all-short ring. -/
theorem power_cycle_of_bracketed_ring (blocks : List (List (RingSegment G)))
    (threshold k : ℕ) (hk : 2 ≤ k) (eight : blocks.length = 8)
    (target : 4*threshold = 2^k)
    (bracket : ∀ b ∈ blocks, 2*(b.map RingSegment.base).sum ≤ threshold ∧
      threshold ≤ 2*((b.map RingSegment.base).sum + 4*(b.map RingSegment.capacity).sum))
    (aligned : 4 ∣ (blocks.flatten.map RingSegment.base).sum)
    (apart : blocks.flatten.Pairwise fun s t => Disjoint s.owned t.owned)
    (joins : blocks.flatten.IsChain fun s t => s.dst = t.src)
    (wrap : ∀ s ∈ blocks.flatten.getLast?, ∀ t ∈ blocks.flatten.head?, s.dst = t.src) :
    HasPowerCycle G := by
  have bounds (bs : List (List (RingSegment G))) (sub : bs ⊆ blocks) :
      2*(bs.flatten.map RingSegment.base).sum ≤ bs.length*threshold ∧
      bs.length*threshold ≤ 2*((bs.flatten.map RingSegment.base).sum +
        4*(bs.flatten.map RingSegment.capacity).sum) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨low,high⟩ := bracket b (sub (List.mem_cons_self ..))
      obtain ⟨l,h⟩ := ih ((List.tail_subset _).trans sub)
      simp only [List.flatten_cons,List.map_append,List.sum_append,List.length_cons,Nat.add_mul,one_mul]
      omega
  obtain ⟨low,high⟩ := bounds blocks (fun _ h => h)
  rw [eight] at low high
  have large : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  exact ⟨k,hk,ring_cycle_interval blocks.flatten _ apart joins wrap (by omega)
    (by omega) (by omega) (by omega)⟩

end Erdos64.FixedOrdinaryGirth
