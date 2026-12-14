import Erdos64.FixedGirthSplice
import Erdos64.FixedGirthFreshPair

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k R : ℕ}

/-- A live end of a chain, including the paths available when the next
connector first hits this end at an arbitrary vertex. -/
structure ChainEnd (G : SimpleGraph V) (k R : ℕ) where
  verts : Finset V
  size : verts.card = k
  root : ↥verts
  reach : ∀ x : ↥verts, ∃ p : (G.induce (verts : Set V)).Walk root x, p.IsPath ∧ p.length ≤ 2*R

/-- Inductive invariant of Section V. Both unused ends can be kept in
full while the fixed paths and arc alternatives are charged to core. -/
structure LiveChain (G : SimpleGraph V) [DecidableEq V] (k R : ℕ) where
  left : ChainEnd G k R
  right : ChainEnd G k R
  apart : Disjoint left.verts right.verts
  core : Finset V
  base : ℕ
  steps : List ℕ
  paths : AdjustableChain G left.root.val right.root.val core base steps
  leftContact : ∀ x ∈ core, x ∈ left.verts → x = left.root.val
  rightContact : ∀ x ∈ core, x ∈ right.verts → x = right.root.val

def ReservoirPair.liveChain {H : Finset V} {l d M : ℕ}
    (B : ReservoirPair G H k R l (l+d) M) : LiveChain G k R where
  left := ⟨B.first,B.first_size,B.left,B.left_paths⟩
  right := ⟨B.second,B.second_size,B.right,fun x => by
    obtain ⟨p,simple,len⟩ := B.right_paths x
    exact ⟨p,simple,by omega⟩⟩
  apart := B.disjoint
  core := B.route₁.support.toFinset ∪ B.route₂.support.toFinset
  base := B.extra+l
  steps := [d]
  paths := B.chain
  leftContact := fun x hx => ((B.contact x (by simpa using hx)).1).mp
  rightContact := fun x hx => ((B.contact x (by simpa using hx)).2).mp

def LiveChain.reverse (A : LiveChain G k R) : LiveChain G k R where
  left := A.right
  right := A.left
  apart := A.apart.symm
  core := A.core
  base := A.base
  steps := A.steps
  paths := A.paths.reverse
  leftContact := A.rightContact
  rightContact := A.leftContact

def LiveChain.vertices (A : LiveChain G k R) : Finset V := A.left.verts ∪ A.right.verts ∪ A.core

theorem LiveChain.vertices_card (A : LiveChain G k R) : A.vertices.card ≤ 2*k+A.core.card := by
  apply (Finset.card_union_le ..).trans
  rw [Finset.card_union_of_disjoint A.apart,A.left.size,A.right.size,two_mul]

theorem ReservoirPair.liveChain_vertices {H : Finset V} {l d M : ℕ}
    (B : ReservoirPair G H k R l (l+d) M) : B.liveChain.vertices = B.vertices := rfl

/-- Once the two touched ends have been oriented toward each other,
the root-to-root bridge leaves the other two ends available. The only
charge for the used reservoirs is the length of their internal paths. -/
theorem LiveChain.join (A B : LiveChain G k R)
    (independent : Disjoint A.vertices B.vertices)
    {a : ↥A.right.verts} {b : ↥B.left.verts} (q : G.Walk a.val b.val) (hq : q.IsPath)
    (firstHit : ∀ x ∈ q.support, x ∈ A.right.verts → x = a.val)
    (lastHit : ∀ x ∈ q.support, x ∈ B.left.verts → x = b.val)
    (unused : ∀ x ∈ q.support, x ∉ A.left.verts ∧ x ∉ B.right.verts)
    (clear : ∀ x ∈ q.support, x ∉ A.core ∧ x ∉ B.core) :
    ∃ C : LiveChain G k R, C.left = A.left ∧ C.right = B.right ∧ C.steps = A.steps++B.steps ∧
      (∃ t ≤ q.length+4*R, C.base = A.base+t+B.base ∧
        C.core.card+1 ≤ A.core.card+B.core.card+t) ∧
      C.vertices ⊆ A.vertices ∪ q.support.toFinset ∪ B.vertices := by
  have leftSub (C : LiveChain G k R) : C.left.verts ⊆ C.vertices :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have rightSub (C : LiveChain G k R) : C.right.verts ⊆ C.vertices :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have coreSub (C : LiveChain G k R) : C.core ⊆ C.vertices := Finset.subset_union_right
  obtain ⟨p,hp,plen⟩ := A.right.reach a
  obtain ⟨r,hr,rlen⟩ := B.left.reach b
  obtain ⟨bridge,simple,len,fromA,toB,cover⟩ := bridge_between_roots
    (independent.mono (rightSub A) (leftSub B)) p r.reverse q hp hr.reverse hq firstHit lastHit
    A.core B.core (fun x hx hc => A.rightContact x hc hx) (fun x hx hc => B.leftContact x hc hx)
    (independent.mono (rightSub A) (coreSub B)) (independent.symm.mono (leftSub B) (coreSub A)) clear
  let S := A.core ∪ bridge.support.toFinset ∪ B.core
  have casesS {x} (hx : x ∈ S) : x ∈ A.core ∨ x ∈ bridge.support ∨ x ∈ B.core := by
    simpa [S,or_assoc] using hx
  have dcore := independent.mono (coreSub A) (coreSub B)
  have inCore (C : LiveChain G k R) : C.left.root.val ∈ C.core ∧ C.right.root.val ∈ C.core := by
    obtain ⟨p,_,_,on⟩ := C.paths [] (List.nil_sublist _)
    exact ⟨on _ p.start_mem_support,on _ p.end_mem_support⟩
  have joined : AdjustableChain G A.left.root.val B.right.root.val S
      (A.base+bridge.length+B.base) (A.steps++B.steps) :=
    A.paths.splice B.paths bridge simple dcore fromA toB
  let C : LiveChain G k R := {
    left := A.left, right := B.right, apart := independent.mono (leftSub A) (rightSub B),
    core := S, base := _, steps := _, paths := joined,
    leftContact := by
      intro x hx ha
      rcases casesS hx with old|mid|fresh
      · exact A.leftContact x old ha
      · rcases cover x mid with hit|hit|hit
        · exact (Finset.disjoint_left.mp A.apart ha hit).elim
        · exact ((unused x hit).1 ha).elim
        · exact (Finset.disjoint_left.mp independent (leftSub A ha) (leftSub B hit)).elim
      · exact (Finset.disjoint_left.mp independent (leftSub A ha) (coreSub B fresh)).elim
    rightContact := by
      intro x hx hb
      rcases casesS hx with old|mid|fresh
      · exact (Finset.disjoint_left.mp independent (coreSub A old) (rightSub B hb)).elim
      · rcases cover x mid with hit|hit|hit
        · exact (Finset.disjoint_left.mp independent (rightSub A hit) (rightSub B hb)).elim
        · exact ((unused x hit).2 hb).elim
        · exact (Finset.disjoint_left.mp B.apart hit hb).elim
      · exact B.rightContact x fresh hb }
  rw [Walk.length_reverse] at len
  refine ⟨C,rfl,rfl,rfl,⟨bridge.length,by omega,rfl,
    splice_core_card _ _ bridge (inCore A).2 (inCore B).1 dcore simple⟩,?_⟩
  intro x hx
  have dest : x ∈ A.vertices ∨ x ∈ q.support ∨ x ∈ B.vertices := by
    rcases Finset.mem_union.mp hx with ends|center
    · exact (Finset.mem_union.mp ends).elim (fun h => Or.inl (leftSub A h)) (fun h => Or.inr (Or.inr (rightSub B h)))
    · rcases casesS center with old|mid|fresh
      · exact Or.inl (coreSub A old)
      · exact (cover x mid).imp (fun h => rightSub A h) (fun h => h.imp_right (fun t => leftSub B t))
      · exact Or.inr (Or.inr (coreSub B fresh))
  simpa [or_assoc] using dest

/-- Either live end can be touched by the shortest connector. Orient
that end to the right without changing the protected vertices or the
set of length choices. -/
theorem LiveChain.orient_contact (A : LiveChain G k R) {x : V}
    (hx : x ∈ A.left.verts ∪ A.right.verts) :
    ∃ C : LiveChain G k R, (C = A ∨ C = A.reverse) ∧ x ∈ C.right.verts := by
  rcases Finset.mem_union.mp hx with l|r
  · exact ⟨A.reverse,Or.inr rfl,l⟩
  · exact ⟨A,Or.inl rfl,r⟩

theorem LiveChain.reverse_vertices (A : LiveChain G k R) : A.reverse.vertices = A.vertices := by
  change A.right.verts ∪ A.left.verts ∪ A.core = _
  rw [Finset.union_comm A.right.verts A.left.verts]; rfl

/-- Direct interface to the shortest connector: interior avoidance of
the two unions of candidate reservoirs suffices. The endpoints can be
arbitrary contact vertices outside the protected cores. -/
theorem LiveChain.join_at_first_contacts (A B : LiveChain G k R)
    (independent : Disjoint A.vertices B.vertices) {a b : V} (q : G.Walk a b)
    (hq : q.IsPath) (ha : a ∈ A.left.verts ∪ A.right.verts) (hb : b ∈ B.left.verts ∪ B.right.verts)
    (inside : ∀ i, 0 < i → i < q.length →
      q.getVert i ∉ A.left.verts ∪ A.right.verts ∧ q.getVert i ∉ B.left.verts ∪ B.right.verts)
    (clear : ∀ x ∈ q.support, x ∉ A.core ∧ x ∉ B.core) :
    ∃ C : LiveChain G k R,
      (C.left = A.left ∨ C.left = A.right) ∧ (C.right = B.left ∨ C.right = B.right) ∧
      C.steps = A.steps++B.steps ∧
      (∃ t ≤ q.length+4*R, C.base = A.base+t+B.base ∧ C.core.card+1 ≤ A.core.card+B.core.card+t) ∧
      C.vertices ⊆ A.vertices ∪ q.support.toFinset ∪ B.vertices := by
  have endOnly (x) (hx : x ∈ q.support) :
      (x ∈ A.left.verts ∪ A.right.verts → x = a) ∧ (x ∈ B.left.verts ∪ B.right.verts → x = b) := by
    obtain ⟨i,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases zero : i = 0
    · subst i; simp only [Walk.getVert_zero]
      exact ⟨fun _ => trivial,fun h => (Finset.disjoint_left.mp independent
        (Finset.mem_union_left _ ha) (Finset.mem_union_left _ h)).elim⟩
    by_cases last : i = q.length
    · subst i; simp only [Walk.getVert_length]
      exact ⟨fun h => (Finset.disjoint_left.mp independent (Finset.mem_union_left _ h)
        (Finset.mem_union_left _ hb)).elim,fun _ => trivial⟩
    have miss := inside i (by omega) (by omega)
    exact ⟨fun h => (miss.1 h).elim,fun h => (miss.2 h).elim⟩
  obtain ⟨X,ox,ax⟩ := A.orient_contact ha
  obtain ⟨Y,oy,by'⟩ := B.orient_contact hb
  have joinOriented (U T : LiveChain G k R) (d : Disjoint U.vertices T.vertices)
      (au : a ∈ U.right.verts) (bt : b ∈ T.left.verts)
      (hits : ∀ x ∈ q.support, (x ∈ U.left.verts ∪ U.right.verts → x = a) ∧
        (x ∈ T.left.verts ∪ T.right.verts → x = b))
      (clean : ∀ x ∈ q.support, x ∉ U.core ∧ x ∉ T.core) :=
    U.join T d (a := ⟨a,au⟩) (b := ⟨b,bt⟩) q hq
      (fun x hx hr => (hits x hx).1 (Finset.mem_union_right _ hr))
      (fun x hx hl => (hits x hx).2 (Finset.mem_union_left _ hl))
      (fun x hx => ⟨fun hl => Finset.disjoint_left.mp U.apart hl
        (((hits x hx).1 (Finset.mem_union_left _ hl)).symm ▸ au),
        fun hr => Finset.disjoint_left.mp T.apart
        (((hits x hx).2 (Finset.mem_union_right _ hr)).symm ▸ bt) hr⟩) clean
  have result := joinOriented X Y.reverse
  rcases ox with rfl|rfl <;> rcases oy with rfl|rfl <;>
    obtain ⟨C,left,right,steps,cost,sub⟩ := result
      (by simpa only [LiveChain.reverse_vertices] using independent) ax by'
      (by simpa only [LiveChain.reverse,Finset.union_comm] using endOnly) clear <;>
    exact ⟨C,by simp [left,LiveChain.reverse],by simp [right,LiveChain.reverse],steps,cost,
      by simpa only [LiveChain.reverse_vertices] using sub⟩

/-- The free ends after a join come from opposite input chains. Thus
the separation used when selecting the fresh component passes to them
even though the two selected ends are now linked by a bridge. -/
theorem LiveChain.remaining_ends_separated [Fintype V] [DecidableRel G.Adj]
    (A B C : LiveChain G k R) (H : Finset V) (gap : ℕ)
    (left : C.left = A.left ∨ C.left = A.right)
    (right : C.right = B.left ∨ C.right = B.right)
    (far : Disjoint B.vertices (regionBall G H A.vertices gap)) :
    Disjoint C.right.verts (regionBall G H C.left.verts gap) := by
  have sub (D : LiveChain G k R) : D.left.verts ⊆ D.vertices ∧ D.right.verts ⊆ D.vertices :=
    ⟨Finset.subset_union_left.trans Finset.subset_union_left,
      Finset.subset_union_right.trans Finset.subset_union_left⟩
  have lc : C.left.verts ⊆ A.vertices := left.elim (fun h => h ▸ (sub A).1) (fun h => h ▸ (sub A).2)
  have rc : C.right.verts ⊆ B.vertices := right.elim (fun h => h ▸ (sub B).1) (fun h => h ▸ (sub B).2)
  apply far.mono rc
  intro x hit
  let y : ↥H := ⟨x,regionBall_subset G H _ gap hit⟩
  obtain ⟨s,hs,p,len⟩ := walk_to_regionBall G H _ gap y hit
  have start : s.val ∈ regionBall G H A.vertices 0 := Finset.mem_inter.mpr ⟨lc hs,s.property⟩
  have reach := regionBall_follow_walk G H A.vertices p 0 start
  exact regionBall_mono G H _ len (by simpa using reach)

/-- One full geometric extension in the expanding graph. Both protected
cores are deleted while the connector is chosen. No contact vertex,
choice of orientation, bridge, or path-avoidance premise is supplied. -/
theorem LiveChain.join_in_expander [Fintype V] [DecidableRel G.Adj]
    (A B : LiveChain G k R) (H Z Y : Finset V) (b j h : ℕ) (K : ℝ)
    (hb : 0 < b) (hK : 1 ≤ K) (order : H.Nonempty)
    (large : 2000*K*b ≤ scale H.card)
    (smallCost : (Z.card : ℝ) ≤ K*(scale H.card)^12)
    (totalCost : ((Z ∪ Y).card : ℝ) ≤ K*(scale H.card)^40)
    (target : (scale H.card)^44 ≤ (2:ℝ)^j) (size : (scale H.card)^40 ≤ k)
    (cores : A.core ∪ B.core ⊆ Z) (independent : Disjoint A.vertices B.vertices)
    (contained : A.vertices ∪ B.vertices ⊆ H)
    (remote : ∀ C ∈ ([A,B] : List (LiveChain G k R)),
      Disjoint (regionBall G (H \ Z) (C.left.verts ∪ C.right.verts) (1000*b*j*(j+2))) Y)
    (localExp : ∀ S ⊆ H, S.Nonempty → S.card < 2^j →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (globalExp : ∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (depth : H.card < 2*2^h) :
    ∃ C : LiveChain G k R, (C.left = A.left ∨ C.left = A.right) ∧
      (C.right = B.left ∨ C.right = B.right) ∧ C.steps = A.steps++B.steps ∧
      (∃ t ≤ 2*(1000*b*j*(j+2)+h*⌈200*(b:ℝ)*(scale H.card)^2⌉₊)+4*R,
        C.base = A.base+t+B.base ∧ C.core.card+1 ≤ A.core.card+B.core.card+t) ∧
      C.vertices ⊆ A.vertices ∪ B.vertices ∪ (H \ (Z ∪ Y)) := by
  let ends (C : LiveChain G k R) := C.left.verts ∪ C.right.verts
  have check (C : LiveChain G k R) (mem : C ∈ [A,B]) :
      ends C ⊆ H ∧ (scale H.card)^40 ≤ (ends C).card ∧
        Disjoint (regionBall G (H \ Z) (ends C) (1000*b*j*(j+2))) Y := by
    have subset : ends C ⊆ C.vertices := Finset.subset_union_left
    have cardBound : k ≤ (ends C).card := C.left.size ▸
      (Finset.card_le_card (Finset.subset_union_left : C.left.verts ⊆ ends C))
    refine ⟨subset.trans (Finset.Subset.trans ?_ contained),size.trans (by exact_mod_cast cardBound),remote C mem⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  obtain ⟨a,b',ha,hb',q,path,len,inner⟩ := polynomial_reservoir_connector G H Z Y (ends A) (ends B)
    b j h K hb hK order large smallCost totalCost target (by
      intro S mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact check A (by simp)
      · exact check B (by simp)) localExp globalExp depth
  let D := H \ (Z ∪ Y)
  let e := Embedding.induce (G := G) (D : Set V)
  let Q := q.map e.toHom
  have safe {x} (hit : x ∈ Q.support) : x ∈ D := by
    rw [show Q.support = q.support.map Subtype.val from Walk.support_map ..] at hit
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
    exact t.property
  have vert {u v : ↥D} (p : (G.induce (D : Set V)).Walk u v) (i : ℕ) :
      (p.map e.toHom).getVert i = (p.getVert i).val := by
    induction p generalizing i with
    | nil => simp [e]; rfl
    | cons edge p ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  have qlen : Q.length = q.length := Walk.length_map ..
  obtain ⟨C,left,right,steps,⟨t,lim,base,cost⟩,sub⟩ := A.join_at_first_contacts B independent Q
    ((Walk.map_isPath_iff_of_injective e.injective).mpr path) ha hb' (fun i pos lt => by
      change _ ∉ ends A ∧ _ ∉ ends B
      rw [show Q.getVert i = (q.getVert i).val from vert q i]
      exact inner i pos (qlen ▸ lt)) (fun x hx => by
      have off := (Finset.mem_sdiff.mp (safe hx)).2
      exact ⟨fun h => off (Finset.mem_union_left _ (cores (Finset.mem_union_left _ h))),
        fun h => off (Finset.mem_union_left _ (cores (Finset.mem_union_right _ h)))⟩)
  refine ⟨C,left,right,steps,⟨t,lim.trans (Nat.add_le_add_right (qlen ▸ len) _),base,cost⟩,?_⟩
  intro x hx
  rcases Finset.mem_union.mp (sub hx) with hit|hit
  · rcases Finset.mem_union.mp hit with old|bridge
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ old)
    · exact Finset.mem_union_right _ (safe (List.mem_toFinset.mp bridge))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hit)

end Erdos64.FixedOrdinaryGirth
