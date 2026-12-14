import Erdos64.ExpanderDegreeMissingPacked
import Erdos64.ExpanderConnectingNetworks

namespace Erdos64.ExpanderDegreeMoments.DegreePackedClosingData

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private any_of_mem from Erdos64.ExpanderNetworkContacts
open private chain_from_head chain_between shared_card from Erdos64.ExpanderConnectingNetworks

variable {n P B D Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : DegreePackedClosingData G P B D Q S)

def legs := [d.sample.first,d.sample.second,d.sample.third]
abbrev target := P/2-7*d.L
noncomputable abbrev stop (xs : List (Fin n)) := erasedStop xs d.target (d.N-d.L)
noncomputable abbrev stoppedTrace (xs : List (Fin n)) := xs.take (d.stop xs+1)
noncomputable abbrev route (xs : List (Fin n)) := chronologicalErase (d.stoppedTrace xs)
noncomputable abbrev initialSet := initialNetwork d.sample.initialLeft d.sample.initialRight
noncomputable abbrev exposed := degreeExposedVertices G B D d.sample.initialLeft d.sample.initialRight
  (d.stoppedTrace d.sample.first) (d.stoppedTrace d.sample.second) (d.stoppedTrace d.sample.third)

noncomputable def terminalSet : Finset (Fin n) := univ.filter fun x ↦
  x ∈ d.sample.terminalLeft ∨ x ∈ d.sample.terminalRight ∨
  ∃ xs ∈ d.legs,∃ e,d.stop xs ≤ e ∧ e ≤ d.stop xs+d.L ∧ xs[e]? = some x

theorem leg_length {xs} (leg : xs ∈ d.legs) : xs.length = d.N+1 := by
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
  rcases leg with rfl | rfl | rfl
  · exact d.valid.1.1
  · exact d.valid.2.1.1
  · exact d.valid.2.2.1.1

theorem leg_chain {xs} (leg : xs ∈ d.legs) : xs.IsChain (fun x y ↦ x = y ∨ G.Adj x y) := by
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
  rcases leg with rfl | rfl | rfl
  · exact half_trace_chain G d.valid.1
  · exact half_trace_chain G d.valid.2.1
  · exact half_trace_chain G d.valid.2.2.1

private theorem collision_symm {xs ys : List (Fin n)}
    (hit : degreeCrossCollision G B D d.N xs ys) : degreeCrossCollision G B D d.N ys xs := by
  obtain ⟨i,hi,j,hj,u,v,hu,hv,col⟩ := hit
  exact ⟨j,hj,i,hi,v,u,hv,hu,(degreeCollision_symm G (2*B) D).mp col⟩

private theorem cross_clear {xs ys : List (Fin n)} (hx : xs ∈ d.legs) (hy : ys ∈ d.legs)
    (ne : xs ≠ ys) : ¬degreeCrossCollision G B D d.N xs ys := by
  have no : ¬anyPair (degreeCrossCollision G B D d.N) d.sample := fun h ↦
    d.avoids (Or.inr (Or.inr (Or.inl h)))
  intro hit
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact ne rfl | exact no (Or.inl hit) | exact no (Or.inr (Or.inl hit)) |
      exact no (Or.inr (Or.inr hit)) | exact no (Or.inl (d.collision_symm hit)) |
      exact no (Or.inr (Or.inl (d.collision_symm hit))) | exact no (Or.inr (Or.inr (d.collision_symm hit)))

private theorem no_cross_vertices {xs ys} (hx : xs ∈ d.legs) (hy : ys ∈ d.legs)
    (safe : ¬degreeCrossCollision G B D d.N xs ys) {u v}
    (hu : u ∈ xs) (hv : v ∈ ys) : ¬DegreeCollision G (2*B) D u v := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
  have ni := (List.getElem?_eq_some_iff.mp hi).choose
  have nj := (List.getElem?_eq_some_iff.mp hj).choose
  rw [d.leg_length hx] at ni
  rw [d.leg_length hy] at nj
  exact fun h ↦ safe ⟨i,mem_range.mpr ni,j,mem_range.mpr nj,u,v,hi,hj,h⟩

theorem legs_disjoint {xs ys} (hx : xs ∈ d.legs) (hy : ys ∈ d.legs) (ne : xs ≠ ys) :
    List.Disjoint xs ys :=
  List.disjoint_left.mpr fun _ hu hv ↦ d.no_cross_vertices hx hy (d.cross_clear hx hy ne) hu hv (Or.inl rfl)

theorem clear_repeated {xs} (leg : xs ∈ d.legs) {i j u v}
    (hi : xs[i]? = some u) (hj : xs[j]? = some v) (far : i+d.L < j) :
    ¬DegreeCollision G (2*B) D u v := by
  have ni := (List.getElem?_eq_some_iff.mp hi).choose
  have nj := (List.getElem?_eq_some_iff.mp hj).choose
  rw [d.leg_length leg] at ni nj
  exact fun col ↦ d.avoids (Or.inr (Or.inl (any_of_mem leg
    ⟨i,mem_range.mpr ni,j,mem_range.mpr nj,far,u,v,hi,hj,col⟩)))

theorem repeated_vertex_gap {xs} (leg : xs ∈ d.legs) {i j v}
    (hi : xs[i]? = some v) (hj : xs[j]? = some v) : j ≤ i+d.L :=
  le_of_not_gt fun far ↦ d.clear_repeated leg hi hj far (Or.inl rfl)

private theorem initial_guarded {x : Fin n} (h : x ∈ d.initialSet) :
    x ∈ guardedVertices G B D (d.sample.initialLeft ++ d.sample.initialRight) := by
  apply (mem_guardedVertices G).mpr
  refine ⟨x,?_,(mem_guardedBall G).mpr (Or.inl rfl)⟩
  simpa [initialNetwork] using h

private theorem initial_clear {xs} (leg : xs ∈ d.legs) {i x} (hi : xs[i]? = some x)
    (guard : x ∈ guardedVertices G B D (d.sample.initialLeft ++ d.sample.initialRight)) : i ≤ d.L := by
  apply le_of_not_gt
  intro late
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [d.leg_length leg] at lt
  exact d.avoids (Or.inr (Or.inr (Or.inr (Or.inl (any_of_mem leg
    ⟨i,mem_Ioc.mpr ⟨late,by omega⟩,x,guard,hi⟩)))))

theorem terminal_bridges_avoid {x : Fin n} (exp : x ∈ d.exposed) :
    x ∉ d.sample.terminalLeft ∧ x ∉ d.sample.terminalRight := by
  have no : ¬degreeTerminalHit G B D d.target (d.N-d.L) d.L d.sample :=
    fun h ↦ d.avoids (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hit (p : List (Fin n)) (len : p.length = 2*d.L+1) (mem : x ∈ p) :
      hitsAt (range (2*d.L+1)) d.exposed p := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    exact ⟨j,mem_range.mpr (by omega),x,exp,hj⟩
  exact ⟨fun h ↦ no (Or.inl (hit _ d.valid.2.2.2.2.2.1.1.1 h)),
    fun h ↦ no (Or.inr (hit _ d.valid.2.2.2.2.2.2.1.1 h))⟩

private theorem prefix_guards {x y : Fin n} {xs} (leg : xs ∈ d.legs)
    (mem : x ∈ d.stoppedTrace xs) (guard : y ∈ guardedBall G B D x) : y ∈ d.exposed := by
  apply mem_union_right
  apply (mem_guardedVertices G).mpr
  refine ⟨x,?_,guard⟩
  simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
  rcases leg with rfl | rfl | rfl <;> simp [mem]

theorem raw_contact_times {xs} (leg : xs ∈ d.legs) {i x} (inside : i ≤ d.stop xs)
    (hit : xs[i]? = some x) :
    (x ∈ d.initialSet → i ≤ d.L) ∧ (x ∈ d.terminalSet → d.stop xs ≤ i+d.L) := by
  refine ⟨fun hx ↦ d.initial_clear leg hit (d.initial_guarded hx),?_⟩
  intro hx
  have raw : x ∈ d.stoppedTrace xs := List.mem_iff_getElem?.2
    ⟨i,(List.getElem?_take_of_lt (by omega : i < d.stop xs+1)).trans hit⟩
  have ⟨hl,hr⟩ := d.terminal_bridges_avoid (d.prefix_guards leg raw ((mem_guardedBall G).mpr (Or.inl rfl)))
  rcases (mem_filter.mp hx).2 with left | right | ⟨ys,hy,e,hlo,_,he⟩
  · contradiction
  · contradiction
  by_cases same : xs = ys
  · subst ys
    exact hlo.trans (d.repeated_vertex_gap leg hit he)
  · exact False.elim (List.disjoint_left.mp (d.legs_disjoint leg hy same)
      (List.mem_iff_getElem?.2 ⟨i,hit⟩) (List.mem_iff_getElem?.2 ⟨e,he⟩))

theorem networks_disjoint : Disjoint d.initialSet d.terminalSet := by
  apply Finset.disjoint_left.mpr
  intro x hi ht
  have exp : x ∈ d.exposed := mem_union_left _ (by simpa [initialNetwork] using hi)
  have ⟨noL,noR⟩ := d.terminal_bridges_avoid exp
  rcases (mem_filter.mp ht).2 with left | right | ⟨xs,leg,e,after,_,atx⟩
  · exact noL left
  · exact noR right
  have lo := (d.packed xs leg).1
  change d.target ≤ d.stop xs at lo
  have margin : P/10+2*d.L < d.target := d.margin
  have early := d.initial_clear leg atx (d.initial_guarded hi)
  omega

theorem contact_bounds {xs} (leg : xs ∈ d.legs) {j x} (atx : (d.route xs)[j]? = some x) :
    (x ∈ d.initialSet → j ≤ d.L) ∧ (x ∈ d.terminalSet → d.target-j ≤ d.L) := by
  have ⟨i,lo,hi,eq⟩ := erased_vertex_time (t := d.stop xs) (m := d.target) (j := j)
    (d.packed xs leg).2.2.1 atx
  have edges := d.raw_contact_times leg (by omega : i ≤ d.stop xs) eq
  exact ⟨fun hx ↦ lo.trans (edges.1 hx),fun hx ↦ by have := edges.2 hx; omega⟩

theorem arc_avoids_networks {xs} (leg : xs ∈ d.legs) {j s} (early : j ∈ earlyStarts (P/10) d.L B d.k)
    {u} (w : ArcWitness G u B s) (cap : GoodBall G u (2*B) D) (start : xs[j+d.k]? = some u) :
    Disjoint (w.routeVertices G) d.initialSet ∧ Disjoint (w.routeVertices G) d.terminalSet ∧
    ∀ ys ∈ d.legs, xs ≠ ys → Disjoint (w.routeVertices G) ys.toFinset := by
  have ⟨lo,hi⟩ := d.early j early
  have enough := (d.packed xs leg).1
  change d.target ≤ d.stop xs at enough
  have margin : P/10+2*d.L < d.target := d.margin
  have rootMem := List.mem_iff_getElem?.2 ⟨_,start⟩
  have small (v : Fin n) (hv : G.edist u v ≤ (B : ENat)) :
      GoodBall G v B D := by
    intro z hz
    apply cap z
    exact (G.edist_triangle (u := u) (v := v) (w := z)).trans
      (by simpa only [two_mul,Nat.cast_add] using add_le_add hv hz)
  have other {ys} (hy : ys ∈ d.legs) (hne : xs ≠ ys) {x} (mem : x ∈ w.routeVertices G)
      (iny : x ∈ ys) : False := d.no_cross_vertices leg hy (d.cross_clear leg hy hne) rootMem iny
    (Or.inr (Or.inl ⟨cap,(w.edist_le_of_mem_routes G mem).trans (by exact_mod_cast (by omega : B ≤ 2*B))⟩))
  refine ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,fun ys hy hne ↦
      Finset.disjoint_left.mpr (fun _ hx hm ↦ other hy hne hx (List.mem_toFinset.mp hm))⟩
  · intro x inside contact
    have near := w.edist_le_of_mem_routes G inside
    have GU : u ∈ guardedVertices G B D (d.sample.initialLeft ++ d.sample.initialRight) := by
      apply (mem_guardedVertices G).mpr
      have e : x ∈ d.sample.initialLeft ++ d.sample.initialRight := by simpa [initialNetwork] using contact
      exact ⟨x,e,(mem_guardedBall G).mpr (Or.inr ⟨small x near,G.edist_comm ▸ near⟩)⟩
    have late := d.initial_clear leg start GU
    omega
  · intro x inside contact
    have near := w.edist_le_of_mem_routes G inside
    have raw : u ∈ d.stoppedTrace xs := List.mem_iff_getElem?.2
      ⟨_,(List.getElem?_take_of_lt (by omega : j+d.k < d.stop xs+1)).trans start⟩
    have rootGood : GoodBall G u B D := fun v hv ↦ cap v
      (hv.trans (by exact_mod_cast (by omega : B ≤ 2*B)))
    have exp := d.prefix_guards leg raw ((mem_guardedBall G).mpr (Or.inr ⟨rootGood,near⟩))
    obtain ⟨hl,hr⟩ := d.terminal_bridges_avoid exp
    rcases (mem_filter.mp contact).2 with left | right | ⟨ys,hy,e,hlo,_,he⟩
    · exact hl left
    · exact hr right
    by_cases same : xs = ys
    · subst ys
      exact d.clear_repeated leg start he (by omega)
        (Or.inr (Or.inl ⟨cap,near.trans (by exact_mod_cast (by omega : B ≤ 2*B))⟩))
    · exact other hy same inside (List.mem_iff_getElem?.2 ⟨e,he⟩)

private theorem bridge_reaches {n t : ℕ} {J : SimpleGraph (Fin n)} {u v : Fin n} {xs}
    {U : Finset (Fin n)} (valid : BridgeFromTo (halfLazy J) t u v xs)
    (inside : ∀ z ∈ xs,z ∈ U) {z} (hz : z ∈ xs) :
    (J.induce (U : Set (Fin n))).Reachable ⟨u,inside _ (List.mem_of_mem_head? valid.1.2.1)⟩ ⟨z,inside _ hz⟩ := by
  have chain := half_trace_chain J valid.1
  have head := valid.1.2.1
  cases xs with
  | nil => simp at head
  | cons r ws =>
    obtain rfl : r = u := by simpa using head
    exact chain_from_head U inside chain hz

theorem initial_connected :
    (G.induce (d.initialSet : Set (Fin n))).Preconnected := by
  have left := d.valid.2.2.2.1
  have right := d.valid.2.2.2.2.1
  have inclL : ∀ z ∈ d.sample.initialLeft, z ∈ d.initialSet := fun _ h ↦
    mem_union_left _ (List.mem_toFinset.mpr h)
  have inclR : ∀ z ∈ d.sample.initialRight, z ∈ d.initialSet := fun _ h ↦
    mem_union_right _ (List.mem_toFinset.mpr h)
  let a : (d.initialSet : Set (Fin n)) := ⟨d.a,inclL _ (List.mem_of_mem_head? left.1.2.1)⟩
  have root (x : (d.initialSet : Set (Fin n))) : (G.induce _).Reachable a x := by
    rcases mem_union.mp x.property with h | h
    · exact bridge_reaches left inclL (List.mem_toFinset.mp h)
    · exact bridge_reaches right inclR (List.mem_toFinset.mp h)
  exact fun x y ↦ (root x).symm.trans (root y)

theorem initial_card : d.initialSet.card ≤ 4*d.L+1 := by
  have l := d.valid.2.2.2.1.1
  have r := d.valid.2.2.2.2.1.1
  have count := shared_card (List.mem_toFinset.mpr (List.mem_of_mem_head? l.2.1))
    (List.mem_toFinset.mpr (List.mem_of_mem_head? r.2.1))
  have bl := (List.toFinset_card_le _).trans l.1.le
  have br := (List.toFinset_card_le _).trans r.1.le
  change (d.sample.initialLeft.toFinset ∪ d.sample.initialRight.toFinset).card ≤ _
  omega

noncomputable abbrev extension (xs : List (Fin n)) := (xs.drop (d.stop xs)).take (d.L+1)

theorem extension_mem {xs} {z : Fin n} : z ∈ d.extension xs ↔
    ∃ e,d.stop xs ≤ e ∧ e ≤ d.stop xs+d.L ∧ xs[e]? = some z := by
  constructor
  · intro mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    change j < ((xs.drop _).take _).length at lt
    rw [List.length_take] at lt
    rw [List.getElem?_take_of_lt (by omega : j < d.L+1),List.getElem?_drop] at hj
    exact ⟨_,by omega,by omega,hj⟩
  · rintro ⟨e,lo,hi,he⟩
    apply List.mem_iff_getElem?.mpr
    refine ⟨e-d.stop xs,?_⟩
    rw [List.getElem?_take_of_lt (by omega : e-d.stop xs < d.L+1),List.getElem?_drop,
      Nat.add_sub_of_le lo]
    exact he

private theorem endpoint_in_extension {xs} (leg : xs ∈ d.legs) (v : Fin n) :
    extendedEndpoint d.target (d.N-d.L) d.L xs v ∈ d.extension xs := by
  have hs := (d.packed xs leg).2.1
  change d.stop xs ≤ d.N-d.L at hs
  have len := d.leg_length leg
  have room := d.room
  have lt : d.stop xs+d.L < xs.length := by omega
  apply d.extension_mem.mpr
  refine ⟨_,Nat.le_add_right (d.stop xs) d.L,le_rfl,?_⟩
  unfold extendedEndpoint
  change xs[d.stop xs+d.L]? = some ((xs.take (d.stop xs+d.L+1)).getLastD v)
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left (by omega),
    Nat.add_sub_cancel,List.getElem?_take_of_lt (by omega),List.getElem?_eq_getElem lt]
  rfl

theorem terminal_connected :
    (G.induce (d.terminalSet : Set (Fin n))).Preconnected := by
  let E := extendedEndpoint (V := Fin n) d.target (d.N-d.L) d.L
  have left := d.valid.2.2.2.2.2.1
  have right := d.valid.2.2.2.2.2.2
  have il : ∀ z ∈ d.sample.terminalLeft,z ∈ d.terminalSet := fun z h ↦
    mem_filter.mpr ⟨mem_univ _,Or.inl h⟩
  have ir : ∀ z ∈ d.sample.terminalRight,z ∈ d.terminalSet := fun z h ↦
    mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl h)⟩
  let a : (d.terminalSet : Set (Fin n)) := ⟨E d.sample.first d.a,il _ (List.mem_of_mem_head? left.1.2.1)⟩
  have ext {xs} (leg : xs ∈ d.legs) {v} (ep : E xs v ∈ d.sample.terminalLeft ∨ E xs v ∈ d.sample.terminalRight)
      (chain : xs.IsChain (fun x y ↦ x = y ∨ G.Adj x y)) {z} (hx : z ∈ d.extension xs) :
      ∃ hz : z ∈ d.terminalSet,(G.induce _).Reachable a ⟨z,hz⟩ := by
    have inside : ∀ z ∈ d.extension xs,z ∈ d.terminalSet := fun z h ↦
      mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨xs,leg,d.extension_mem.mp h⟩)⟩
    have part := chain_between _ inside ((chain.drop _).take _) (d.endpoint_in_extension leg v) hx
    refine ⟨inside _ hx,?_⟩
    rcases ep with h | h
    · exact (bridge_reaches left il h).trans part
    · exact (bridge_reaches right ir h).trans part
  have root (z : (d.terminalSet : Set (Fin n))) : (G.induce _).Reachable a z := by
    rcases (mem_filter.mp z.property).2 with h | h | ⟨xs,leg,h⟩
    · exact bridge_reaches left il h
    · exact bridge_reaches right ir h
    have hx := d.extension_mem.mpr h
    have casesLeg := leg
    simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at casesLeg
    rcases casesLeg with rfl | rfl | rfl
    · exact (ext leg (Or.inl (List.mem_of_mem_head? left.1.2.1)) (half_trace_chain G d.valid.1) hx).choose_spec
    · exact (ext leg (Or.inl (List.mem_iff_getElem?.mpr ⟨_,left.2⟩)) (half_trace_chain G d.valid.2.1) hx).choose_spec
    · exact (ext leg (Or.inr (List.mem_iff_getElem?.mpr ⟨_,right.2⟩)) (half_trace_chain G d.valid.2.2.1) hx).choose_spec
  exact fun x y ↦ (root x).symm.trans (root y)

theorem terminal_card : d.terminalSet.card ≤ 7*d.L+1 := by
  let A := d.sample.terminalLeft.toFinset
  let B' := d.sample.terminalRight.toFinset
  let X := (d.extension d.sample.first).toFinset
  let Y := (d.extension d.sample.second).toFinset
  let Z := (d.extension d.sample.third).toFinset
  have l := d.valid.2.2.2.2.2.1
  have r := d.valid.2.2.2.2.2.2
  have a := List.mem_toFinset.mpr (List.mem_of_mem_head? l.1.2.1)
  have b := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨_,l.2⟩)
  have c := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨_,r.2⟩)
  have ax := List.mem_toFinset.mpr (d.endpoint_in_extension (xs := d.sample.first) (by simp [legs]) d.a)
  have by' := List.mem_toFinset.mpr (d.endpoint_in_extension (xs := d.sample.second) (by simp [legs]) d.b)
  have cz := List.mem_toFinset.mpr (d.endpoint_in_extension (xs := d.sample.third) (by simp [legs]) d.c)
  have h₁ : (A ∪ B').card+1 ≤ A.card+B'.card :=
    shared_card a (List.mem_toFinset.mpr (List.mem_of_mem_head? r.1.2.1))
  have h₂ : (A ∪ B' ∪ X).card+1 ≤ (A ∪ B').card+X.card := shared_card (mem_union_left _ a) ax
  have h₃ : (A ∪ B' ∪ X ∪ Y).card+1 ≤ (A ∪ B' ∪ X).card+Y.card :=
    shared_card (mem_union_left _ (mem_union_left _ b)) by'
  have h₄ : (A ∪ B' ∪ X ∪ Y ∪ Z).card+1 ≤ (A ∪ B' ∪ X ∪ Y).card+Z.card :=
    shared_card (mem_union_left _ (mem_union_left _ (mem_union_right _ c))) cz
  have ext (xs) : (d.extension xs).toFinset.card ≤ d.L+1 :=
    (List.toFinset_card_le _).trans (by simp [extension])
  have la : A.card ≤ 2*d.L+1 := (List.toFinset_card_le _).trans l.1.1.le
  have lb : B'.card ≤ 2*d.L+1 := (List.toFinset_card_le _).trans r.1.1.le
  have lx : X.card ≤ d.L+1 := ext _
  have ly : Y.card ≤ d.L+1 := ext _
  have lz : Z.card ≤ d.L+1 := ext _
  have sub : d.terminalSet ⊆ A ∪ B' ∪ X ∪ Y ∪ Z := by
    intro x hx
    simp only [mem_union]
    rcases (mem_filter.mp hx).2 with h | h | ⟨xs,leg,h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_toFinset.mpr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_toFinset.mpr h))))
    have e := List.mem_toFinset.mpr (d.extension_mem.mpr h)
    simp only [legs,List.mem_cons,List.not_mem_nil,or_false] at leg
    rcases leg with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inr e))
    · exact Or.inl (Or.inr e)
    · exact Or.inr e
  have := card_le_card sub
  omega

end Erdos64.ExpanderDegreeMoments.DegreePackedClosingData
