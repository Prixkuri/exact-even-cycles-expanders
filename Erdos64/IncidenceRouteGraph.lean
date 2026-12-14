import Erdos64.IncidencePathPacking
import Erdos64.FixedGirthRing

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S U W : Finset V} {t : ℕ}

/-- The oriented path data on one interior in a packing. -/
structure PackedLink (G : SimpleGraph V) (S U : Finset V) (t : ℕ) where
  src : ↥S
  dst : ↥S
  distinct : src ≠ dst
  srcOff : src.val ∉ U
  walk : G.Walk src.val dst.val
  simple : walk.IsPath
  length : walk.length = t
  support : walk.support.toFinset = insert src.val (insert dst.val U)
  interiorOff : Disjoint U S

theorem RouteInterior.exists_link (route : RouteInterior G S t U) : Nonempty (PackedLink G S U t) := by
  obtain ⟨a,ha,b,hb,ne,x,y,p,ax,by',path,len,rfl,dis⟩ := route
  have off (v) (hv : v ∈ S) : v ∉ p.support := fun h =>
    Finset.disjoint_left.mp dis (List.mem_toFinset.mpr h) hv
  let w := Walk.cons ax (p.concat by'.symm)
  refine ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun h => ne (congrArg Subtype.val h),by simpa using off _ ha,
    w,?_,?_,?_,dis⟩⟩
  · exact (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.concat_isPath_iff _).mpr ⟨path,off _ hb⟩,
      by simp [Walk.support_concat,off _ ha,ne]⟩
  · simpa [w,Nat.add_assoc] using len
  · ext v; simp [w,Walk.support_concat,or_left_comm,or_assoc,or_comm]

def PackedLink.flip (L : PackedLink G S U t) : PackedLink G S U t where
  src := L.dst
  dst := L.src
  distinct := L.distinct.symm
  srcOff := fun h => Finset.disjoint_left.mp L.interiorOff h L.dst.property
  walk := L.walk.reverse
  simple := L.simple.reverse
  length := (Walk.length_reverse _).trans L.length
  support := by rw [Walk.support_reverse,List.toFinset_reverse,L.support,Finset.insert_comm]
  interiorOff := L.interiorOff

def PackedLink.segment (L : PackedLink G S U t) : RingSegment G :=
  RingSegment.turn L.walk L.simple (Nat.pos_of_ne_zero fun zero =>
    L.distinct (Subtype.ext (L.walk.eq_of_length_eq_zero zero)))

private theorem PackedLink.owned_eq (L : PackedLink G S U t) :
    L.segment.owned = (↑(insert L.dst.val U) : Set V) := by
  ext v
  change (v ∈ L.walk.support.toFinset ∧ v ≠ L.src.val) ↔ _
  rw [L.support]
  simp only [Finset.mem_coe,Finset.mem_insert]
  constructor
  · rintro ⟨h,n⟩; exact h.resolve_left n
  · intro h
    refine ⟨Or.inr h,?_⟩
    rintro rfl
    exact h.elim (fun eq => L.distinct (Subtype.ext eq)) L.srcOff

theorem PackedLink.owned_disjoint (L : PackedLink G S U t) (K : PackedLink G S W t)
    (apart : Disjoint U W) (ne : L.dst ≠ K.dst) : Disjoint L.segment.owned K.segment.owned := by
  rw [L.owned_eq,K.owned_eq]
  apply Set.disjoint_left.mpr
  intro v hv hw
  rcases Finset.mem_insert.mp hv with rfl|hv
  · rcases Finset.mem_insert.mp hw with eq|hw
    · exact ne (Subtype.ext eq)
    · exact Finset.disjoint_left.mp K.interiorOff hw L.dst.property
  · rcases Finset.mem_insert.mp hw with rfl|hw
    · exact Finset.disjoint_left.mp L.interiorOff hv K.dst.property
    · exact Finset.disjoint_left.mp apart hv hw

theorem PackedLink.parallel_cycle (L : PackedLink G S U t) (K : PackedLink G S W t)
    (apart : Disjoint U W) (src : L.src = K.src) (dst : L.dst = K.dst) (len : 2 ≤ t) :
    HasCycleLength G (2*t) := by
  let parts := [L.segment,K.flip.segment]
  have dis := L.owned_disjoint K.flip apart (show L.dst ≠ K.src from src ▸ L.distinct.symm)
  have cycle := ring_cycle_of_choices parts (fun _ => 0) (fun _ => Nat.zero_le _) (by simpa [parts] using dis)
    (by simp [parts,PackedLink.segment,RingSegment.turn,PackedLink.flip,dst])
    (by simp [parts,PackedLink.segment,RingSegment.turn,PackedLink.flip,src])
    (by simp [parts,PackedLink.segment,RingSegment.turn,PackedLink.flip,L.length,K.length]; omega)
  simpa [parts,PackedLink.segment,RingSegment.turn,PackedLink.flip,L.length,K.length,two_mul] using cycle

theorem PackedLink.distinct_edges {k : ℕ} (L : PackedLink G S U (2^(k+1))) (K : PackedLink G S W (2^(k+1)))
    (apart : Disjoint U W) (avoid : ¬ HasPowerCycle G) : s(L.src,L.dst) ≠ s(K.src,K.dst) := by
  intro eq
  have len : 2 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
  have finish (h : HasCycleLength G (2*2^(k+1))) : False :=
    avoid ⟨k+2,by omega,by simpa only [pow_succ' (n := k+1)] using h⟩
  rcases Sym2.mk_eq_mk_iff.mp eq with same|rev
  · exact finish (L.parallel_cycle K apart (congrArg Prod.fst same) (congrArg Prod.snd same) len)
  · exact finish (L.parallel_cycle K.flip apart (congrArg Prod.fst rev) (congrArg Prod.snd rev) len)

/-- Read a cycle in an endpoint graph as the cyclic list of its oriented
paths. Its edges distinguish interiors and its destinations distinguish
the shared endpoints, including at the closing seam. -/
theorem cycle_lift_of_packed_links (J : SimpleGraph ↥S) (interior : J.Dart → Finset V)
    (link : ∀ d, PackedLink G S (interior d) t) (src : ∀ d, (link d).src = d.fst)
    (dst : ∀ d, (link d).dst = d.snd)
    (apart : ∀ a b, a.edge ≠ b.edge → Disjoint (interior a) (interior b))
    (pos : 0 < t) {n : ℕ} (cycle : HasCycleLength J n) : HasCycleLength G (n*t) := by
  obtain ⟨v,p,hp,rfl⟩ := cycle
  let f (d : J.Dart) := (link d).segment
  have edges : p.darts.Pairwise (fun a b => a.edge ≠ b.edge) :=
    (List.pairwise_map ..).mp hp.edges_nodup
  have ends : p.darts.Pairwise (fun a b => a.snd ≠ b.snd) := by
    apply (List.pairwise_map (f := fun d : J.Dart => d.snd) ..).mp
    rw [p.map_snd_darts]
    exact hp.support_nodup
  have dis : (p.darts.map f).Pairwise fun a b => Disjoint a.owned b.owned := by
    apply (List.pairwise_map ..).mpr
    exact (edges.and ends).imp (fun {a b} h => (link a).owned_disjoint (link b) (apart _ _ h.1)
      (by simpa only [dst] using h.2))
  have joins : (p.darts.map f).IsChain fun a b => a.dst = b.src := by
    apply List.isChain_map_of_isChain f _ p.isChain_dartAdj_darts
    intro a b same
    exact congrArg Subtype.val ((dst a).trans (same.trans (src b).symm))
  have darts : p.darts ≠ [] := by
    intro empty
    have len := p.length_darts
    rw [empty] at len
    have := hp.three_le_length
    simp only [List.length_nil] at len
    omega
  have wrap : ∀ a ∈ (p.darts.map f).getLast?, ∀ b ∈ (p.darts.map f).head?, a.dst = b.src := by
    intro a ha b hb
    rw [List.getLast?_map,List.getLast?_eq_some_getLast darts] at ha
    rw [List.head?_map,List.head?_eq_some_head darts] at hb
    have eqA : a = f (p.darts.getLast darts) := by simpa [eq_comm] using ha
    have eqB : b = f (p.darts.head darts) := by simpa [eq_comm] using hb
    subst a; subst b
    apply congrArg Subtype.val
    exact (dst _).trans ((p.getLast_darts_snd darts).trans ((p.head_darts_fst darts).symm.trans (src _).symm))
  have len : ((p.darts.map f).map (fun s => s.base+4*0)).sum = p.length*t := by
    simp [f,PackedLink.segment,RingSegment.turn,List.map_map,Function.comp_def,PackedLink.length]
  have h3 := hp.three_le_length
  have enough : 3 ≤ p.length*t := h3.trans (Nat.le_mul_of_pos_right _ pos)
  rw [← len]
  exact ring_cycle_of_choices _ (fun _ => 0) (fun _ => Nat.zero_le _) dis joins wrap (len ▸ enough)

/-- The endpoint graph of a packing has exactly one edge per route.
Every one of its cycles lifts with the same length multiplier. -/
theorem RoutePacking.endpoint_graph {k : ℕ} (P : RoutePacking G S (2^(k+1)))
    (avoid : ¬ HasPowerCycle G) :
    ∃ J : SimpleGraph ↥S, Nat.card J.edgeSet = P.family.card ∧
      (∀ n, HasCycleLength J n → HasCycleLength G (n*2^(k+1))) ∧ ¬ HasPowerCycle J := by
  classical
  let L (u : ↥P.family) := (P.realizes u.val u.property).exists_link.some
  let edge (u : ↥P.family) := s((L u).src,(L u).dst)
  have inj : Function.Injective edge := by
    intro u w same
    by_contra ne
    exact (L u).distinct_edges (L w) (P.apart u.property w.property (fun eq => ne (Subtype.ext eq))) avoid same
  let E := Finset.univ.image edge
  let J : SimpleGraph ↥S := fromEdgeSet (E : Set (Sym2 ↥S))
  have eq : J.edgeSet = (E : Set (Sym2 ↥S)) := by
    ext z
    rw [show J.edgeSet = _ from edgeSet_fromEdgeSet _]
    constructor
    · exact And.left
    · intro hz
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨hz,fun diag => (L u).distinct (Sym2.mk_isDiag_iff.mp diag)⟩
  have count : Nat.card J.edgeSet = P.family.card := by
    rw [eq,Nat.card_eq_fintype_card,show Fintype.card ↥(E : Set (Sym2 ↥S)) = E.card from Fintype.card_coe E]
    simp [E,Finset.card_image_of_injective _ inj]
  have find (d : J.Dart) : ∃ u : ↥P.family, edge u = d.edge := by
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp (show d.edge ∈ E from d.adj.1)
    exact ⟨u,eq⟩
  choose pick picked using find
  have orient (d : J.Dart) : ∃ l : PackedLink G S (pick d).val (2^(k+1)), l.src = d.fst ∧ l.dst = d.snd := by
    rcases Sym2.mk_eq_mk_iff.mp (picked d) with same|rev
    · exact ⟨L _,congrArg Prod.fst same,congrArg Prod.snd same⟩
    · exact ⟨(L _).flip,congrArg Prod.snd rev,congrArg Prod.fst rev⟩
  choose oriented src dst using orient
  have lift (n) (h : HasCycleLength J n) : HasCycleLength G (n*2^(k+1)) :=
    cycle_lift_of_packed_links J _ oriented src dst (fun a b ne =>
      P.apart (pick a).property (pick b).property (fun same => ne ((picked a).symm.trans
        ((congrArg edge (Subtype.ext same)).trans (picked b))))) (by positivity) h
  refine ⟨J,count,lift,?_⟩
  rintro ⟨m,hm,cycle⟩
  exact avoid ⟨m+(k+1),by omega,by simpa only [pow_add] using lift _ cycle⟩

end Erdos64.FixedOrdinaryGirth
