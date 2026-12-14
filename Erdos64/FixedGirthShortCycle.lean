import Erdos64.FixedGirthScales
import Erdos64.OrdinaryGirth
import Erdos64.BipartiteProjection

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph HighEvenGirth SpectralGrowth
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option exponentiation.threshold 512 in
/-- Section 4.5, part II. The actual split graph over the two-core meets
the spectral cutoff whenever degree-two vertices account for at most 0.49e. -/
theorem short_cycle_of_few_degree_two [Nonempty V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (minDeg : ∀ v, 2 ≤ J.degree v)
    (few : 100*(Finset.univ.filter fun v => J.degree v = 2).card ≤ 49*J.edgeFinset.card)
    (large : 2^(2^(400:ℕ)) ≤ Fintype.card (SplitVertex J))
    (avoid : ¬ HasPowerCycle J) :
    ∃ t, HasCycleLength J t ∧
      t < ⌈200000 * Real.logb 2 (Real.logb 2 (15*(Fintype.card (SplitVertex J):ℝ)))⌉₊ := by
  classical
  let Z := splitGraph J
  have deg (a : SplitVertex J) : Z.degree a = min 3 (J.degree a.1) :=
    ((Z.card_neighborSet_eq_degree a).symm.trans Nat.card_eq_fintype_card.symm).trans (split_neighbor_card a)
  have range (a : SplitVertex J) : Z.degree a = 2 ∨ Z.degree a = 3 := by
    clear large; rw [deg]; have := minDeg a.1; omega
  have count := split_degree_three_count (G := J) minDeg
  have sz := card_split_vertices (G := J) minDeg
  have tri : (trivalent Z).card + 2*(Finset.univ.filter fun v => J.degree v = 2).card =
      2*J.edgeFinset.card := by simpa only [trivalent,deg] using count
  have enough : 40002 * Fintype.card (SplitVertex J) ≤ 99999 * (trivalent Z).card := by
    clear large
    omega
  obtain ⟨x,p,hp,len⟩ := J.exists_girth_eq_length.mpr (not_acyclic_of_min_two minDeg)
  refine ⟨p.length,⟨x,p,hp,rfl⟩,?_⟩
  by_contra! long
  rw [← len] at long
  apply avoid
  apply powerCycle_of_reduced_core (G := J) (splitProjection J) (fun _ => splitProjection_injOn _)
    range (Or.inl enough) large (by linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (SplitVertex J))])
    (by clear large; omega) long (scale := 1) (Or.inl rfl)
  intro t ht
  simpa using ht

/-- The 4.4 density case directly satisfies the degree-two threshold. -/
theorem few_of_dense (J : SimpleGraph V) [DecidableRel J.Adj]
    (dense : 22*Fintype.card V ≤ 10*J.edgeFinset.card) :
    100*(Finset.univ.filter fun v => J.degree v = 2).card ≤ 49*J.edgeFinset.card := by
  have bound := Finset.card_le_univ (Finset.univ.filter fun v => J.degree v = 2)
  omega

/-- In the subcubic 2.98 case each degree-two vertex contributes exactly
one unit of deficit in the handshake identity. -/
theorem few_of_subcubic (J : SimpleGraph V) [DecidableRel J.Adj]
    (range : ∀ v, J.degree v = 2 ∨ J.degree v = 3)
    (dense : 149*Fintype.card V ≤ 100*J.edgeFinset.card) :
    100*(Finset.univ.filter fun v => J.degree v = 2).card ≤ 49*J.edgeFinset.card := by
  classical
  have row (v : V) : J.degree v + (if J.degree v = 2 then 1 else 0) = 3 := by
    rcases range v with h|h <;> simp [h]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => row v)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,J.sum_degrees_eq_twice_card_edges] at total
  simp only [Nat.cast_id] at total
  omega

/-- The split order is comparable to the original order, uniformly for fixed b. -/
theorem split_order_bounds (J : SimpleGraph V) [DecidableRel J.Adj] (b : ℕ)
    (minDeg : ∀ v, 2 ≤ J.degree v) (maxDeg : ∀ v, J.degree v ≤ b) :
    2 * Fintype.card V ≤ Fintype.card (SplitVertex J) ∧
      Fintype.card (SplitVertex J) ≤ (b+1) * Fintype.card V := by
  classical
  have lo := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => minDeg v)
  have hi := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => maxDeg v)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    J.sum_degrees_eq_twice_card_edges] at lo hi
  rw [card_split_vertices (G := J) minDeg, Nat.add_mul, Nat.one_mul, Nat.mul_comm b]
  have count := Finset.card_le_univ (Finset.univ.filter fun v => J.degree v = 2)
  omega

set_option exponentiation.threshold 512 in
/-- A short cycle in terms of the original core order and maximum degree,
for either of the two density regimes in the manuscript. -/
theorem short_cycle_of_core_density [Nonempty V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (b : ℕ) (minDeg : ∀ v, 2 ≤ J.degree v) (maxDeg : ∀ v, J.degree v ≤ b)
    (density : 22*Fintype.card V ≤ 10*J.edgeFinset.card ∨
      ((∀ v, J.degree v = 2 ∨ J.degree v = 3) ∧ 149*Fintype.card V ≤ 100*J.edgeFinset.card))
    (large : 2^(2^(400:ℕ)) ≤ Fintype.card V) (avoid : ¬ HasPowerCycle J) :
    ∃ t, HasCycleLength J t ∧
      t < ⌈200000 * Real.logb 2 (Real.logb 2 (15*(((b+1)*Fintype.card V : ℕ):ℝ)))⌉₊ := by
  obtain ⟨lo,hi⟩ := split_order_bounds J b minDeg maxDeg
  have lower : Fintype.card V ≤ Fintype.card (SplitVertex J) := by clear large; omega
  have few := density.elim (few_of_dense J) (fun h => few_of_subcubic J h.1 h.2)
  obtain ⟨t,cycle,short⟩ := short_cycle_of_few_degree_two J minDeg few (large.trans lower) avoid
  refine ⟨t,cycle,short.trans_le (Nat.ceil_mono ?_)⟩
  have pos : (1:ℝ) ≤ Fintype.card (SplitVertex J) := by
    exact_mod_cast (Fintype.card_pos (α := V)).trans_le lower
  have monotone : (Fintype.card (SplitVertex J):ℝ) ≤ (((b+1)*Fintype.card V : ℕ):ℝ) := by exact_mod_cast hi
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact Real.logb_pos (by norm_num) (by linarith only [pos])
  · apply Real.logb_le_logb_of_le (by norm_num) (by linarith only [pos])
    linarith only [monotone]

private theorem coreEdgeCount {Y : Type*} [Fintype Y] (F : SimpleGraph Y) [DecidableRel F.Adj] : Nat.card F.edgeSet = F.edgeFinset.card := by
  rw [Nat.card_eq_fintype_card]; exact (Set.toFinset_card _).symm



/-- Deleting X and peeling vertices of degree at most one preserves every
unit of surplus left after budgeting b edges per deleted vertex. This gives
both the density and the order estimate used for the short-cycle core. -/
theorem core_after_deletion {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (b k : ℕ) (hk : 0 < k) (cap : ∀ v, G.degree v ≤ b)
    (budget : Fintype.card V + k + b*X.card ≤ G.edgeFinset.card) :
    ∃ C : PeeledCore (G.induce (↑X : Set V)ᶜ), Nonempty C.Vertex ∧
      Nat.card C.Vertex + k ≤ Nat.card C.graph.edgeSet ∧
      2*k + 2*Nat.card C.Vertex ≤ b*Nat.card C.Vertex ∧
      Nat.card C.Vertex ≤ Fintype.card V := by
  classical
  let S := (↑X : Set V)ᶜ
  let J := G.induce S
  have cost := edges_after_deletion G X
  have sumLe := Finset.sum_le_sum (s := X) (fun v _ => cap v)
  simp only [Finset.sum_const, smul_eq_mul] at sumLe
  rw [Nat.mul_comm X.card] at sumLe
  rw [← coreEdgeCount, ← coreEdgeCount] at cost
  rw [← coreEdgeCount] at budget
  have kept : Fintype.card V + k ≤ Nat.card J.edgeSet := by
    change Nat.card G.edgeSet ≤ Nat.card J.edgeSet + _ at cost
    omega
  have sub := Fintype.card_le_of_injective (Subtype.val : S → V) Subtype.val_injective
  obtain ⟨C⟩ := exists_peeledCore J
  letI := C.finite_vertex
  letI : Fintype C.Vertex := Fintype.ofFinite _
  have excess := C.excess
  have subNat : Nat.card S ≤ Fintype.card V := Nat.card_eq_fintype_card.le.trans sub
  have positive : Nat.card S < Nat.card J.edgeSet := by
    exact lt_of_lt_of_le (by omega) kept
  have maxJ (v : S) : Nat.card (J.neighborSet v) ≤ b := by
    have bound := Nat.card_le_card_of_injective _
      (((SimpleGraph.Embedding.induce (G := G) S).mapNeighborSet v).injective)
    apply bound.trans
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using cap v
  have deg (v : C.Vertex) : C.graph.degree v ≤ b := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using C.maxDegree_le maxJ v
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset C.Vertex)) (fun v _ => deg v)
  rw [C.graph.sum_degrees_eq_twice_card_edges,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Nat.mul_comm (Fintype.card C.Vertex) b, ← coreEdgeCount, ← Nat.card_eq_fintype_card (α := C.Vertex)] at total
  have order := (Fintype.card_le_of_injective C.inclusion C.inclusion.injective).trans sub
  exact ⟨C,C.nonempty_of_positive_excess positive,by omega,by omega,
    Nat.card_eq_fintype_card.le.trans order⟩

private theorem degree_surplus {Y : Type*} [Fintype Y] (F : SimpleGraph Y) [DecidableRel F.Adj]
    (h : ∀ y, 2 ≤ F.degree y) :
    (∑ y, (F.degree y - 2)) + 2 * Fintype.card Y = 2 * F.edgeFinset.card := by
  rw [← F.sum_degrees_eq_twice_card_edges]
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset Y)) rfl (fun y _ => Nat.sub_add_cancel (h y))
  simpa [Finset.sum_add_distrib, Nat.mul_comm] using eq

/-- For an embedded core, new degree-two vertices consume at least one
unit each of the degree surplus lost between the two graphs. -/
theorem newly_two_surplus {Y : Type*} [Fintype Y] (G : SimpleGraph V) (F : SimpleGraph Y)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (i : F ↪g G)
    (minG : ∀ v, 2 ≤ G.degree v) (minF : ∀ v, 2 ≤ F.degree v) :
    (Finset.univ.filter fun y => F.degree y = 2 ∧ 3 ≤ G.degree (i y)).card +
      2*F.edgeFinset.card + 2*Fintype.card V ≤ 2*G.edgeFinset.card + 2*Fintype.card Y := by
  classical
  have row (y : Y) :
      (if F.degree y = 2 ∧ 3 ≤ G.degree (i y) then 1 else 0) + (F.degree y - 2) ≤ G.degree (i y) - 2 := by
    have deg := Fintype.card_le_of_injective _ (i.mapNeighborSet y).injective
    simp only [card_neighborSet_eq_degree] at deg
    split <;> omega
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) (fun y _ => row y)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at total
  have subset := Finset.sum_le_sum_of_subset (f := fun v => G.degree v - 2)
    (Finset.subset_univ ((Finset.univ : Finset Y).map i.toEmbedding))
  rw [Finset.sum_map] at subset
  change (∑ y, (G.degree (i y) - 2)) ≤ _ at subset
  have g := degree_surplus G minG
  have f := degree_surplus F minF
  have combined := total.trans subset
  rw [← g, ← f]
  dsimp only at combined
  clear g f total subset
  omega

/-- Section 4.5, case B: at most twice the degree cost of deleting X
vertices of the surviving core have newly fallen to degree two. -/
theorem newly_two_after_deletion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minG : ∀ v, 2 ≤ G.degree v) (X : Finset V)
    (C : PeeledCore (G.induce (↑X : Set V)ᶜ)) [Fintype C.Vertex] :
    (Finset.univ.filter fun y => C.graph.degree y = 2 ∧ 3 ≤ G.degree (C.inclusion y).val).card
      ≤ 2 * ∑ v ∈ X, G.degree v := by
  classical
  let S := (↑X : Set V)ᶜ
  let i := C.inclusion.trans (SimpleGraph.Embedding.induce (G := G) S)
  have minF (y : C.Vertex) : 2 ≤ C.graph.degree y := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using C.minDegree y
  have bound := newly_two_surplus G C.graph i minG minF
  have cost := edges_after_deletion G X
  rw [← coreEdgeCount, ← coreEdgeCount] at cost
  rw [← coreEdgeCount, ← coreEdgeCount] at bound
  have excess := C.excess
  have order : Nat.card S ≤ Fintype.card V := Nat.card_eq_fintype_card.le.trans
    (Fintype.card_le_of_injective (Subtype.val : S → V) Subtype.val_injective)
  rw [← Nat.card_eq_fintype_card (α := C.Vertex)] at bound
  change (Finset.univ.filter fun y => C.graph.degree y = 2 ∧ 3 ≤ G.degree (C.inclusion y).val).card +
    _ + _ ≤ _ at bound
  dsimp only [S] at order
  omega

/-- Every degree-two core vertex with a degree-two neighbor lies in the
closed neighborhood of a newly degree-two vertex. Each such neighborhood
has at most three vertices. -/
theorem bad_midpoints_after_deletion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minG : ∀ v, 2 ≤ G.degree v)
    (separated : ∀ a b, G.Adj a b → G.degree a = 2 → G.degree b ≠ 2)
    (X : Finset V) (C : PeeledCore (G.induce (↑X : Set V)ᶜ)) [Fintype C.Vertex] :
    (Finset.univ.filter fun y => C.graph.degree y = 2 ∧
      ∃ z, C.graph.Adj y z ∧ C.graph.degree z = 2).card ≤ 6 * ∑ v ∈ X, G.degree v := by
  classical
  let N := Finset.univ.filter fun y => C.graph.degree y = 2 ∧ 3 ≤ G.degree (C.inclusion y).val
  let bad := Finset.univ.filter fun y => C.graph.degree y = 2 ∧
    ∃ z, C.graph.Adj y z ∧ C.graph.degree z = 2
  have cover : bad ⊆ N ∪ N.biUnion (fun z => C.graph.neighborFinset z) := by
    intro y hy
    obtain ⟨dy,z,adj,dz⟩ := (Finset.mem_filter.mp hy).2
    by_cases high : 3 ≤ G.degree (C.inclusion y).val
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,dy,high⟩)
    have yz : G.Adj (C.inclusion y).val (C.inclusion z).val := C.inclusion.map_rel_iff.mpr adj
    have orig := minG (C.inclusion y).val
    have other := separated _ _ yz (by omega)
    have low := minG (C.inclusion z).val
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dz,by omega⟩,(C.graph.mem_neighborFinset _ _).mpr adj.symm⟩)
  have bound : (N.biUnion (fun z => C.graph.neighborFinset z)).card ≤ N.card * 2 := by
    calc
      _ ≤ ∑ z ∈ N, (C.graph.neighborFinset z).card := Finset.card_biUnion_le
      _ = ∑ _z ∈ N, 2 := Finset.sum_congr rfl (fun z hz =>
        (C.graph.card_neighborFinset_eq_degree z).trans (Finset.mem_filter.mp hz).2.1)
      _ = _ := by simp
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have newCount : N.card ≤ 2 * ∑ v ∈ X, G.degree v := newly_two_after_deletion G minG X C
  change bad.card ≤ _
  omega

/-- The graph on the high vertices of the core, with one edge for each
degree-two vertex whose neighbors are both high (Section 4.5, case B). -/
theorem high_vertex_projection {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (avoid : ¬ HasPowerCycle J) :
    let A := {v : V // 3 ≤ J.degree v}
    let B := {v : V // J.degree v = 2 ∧ ∀ w, J.Adj v w → 3 ≤ J.degree w}
    ∃ P : SimpleGraph A, Nat.card P.edgeSet = Nat.card B ∧
      (∀ a, Nat.card (P.neighborSet a) ≤ J.degree a.val) ∧
      (∀ t, HasCycleLength P t → HasCycleLength J (2*t)) ∧ ¬ HasPowerCycle P := by
  classical
  intro A B
  have endpoints (b : B) : ∃ q : A × A, q.1 ≠ q.2 ∧ J.Adj q.1.val b.val ∧ J.Adj q.2.val b.val := by
    have two : Nat.card (J.neighborSet b.val) = 2 := by
      rw [Nat.card_eq_fintype_card,J.card_neighborSet_eq_degree,b.property.1]
    obtain ⟨x,y,xy,_⟩ := Nat.card_eq_two_iff.mp two
    refine ⟨(⟨x.val,b.property.2 _ x.property⟩,⟨y.val,b.property.2 _ y.property⟩),?_,x.property.symm,y.property.symm⟩
    exact fun h => xy (Subtype.ext (congrArg (fun a : A => a.val) h))
  choose ends distinct adj using endpoints
  have dis (a : A) (b : B) : a.val ≠ b.val := by
    intro eq
    have d := a.property
    rw [eq,b.property.1] at d
    omega
  obtain ⟨edges,deg,f,inj⟩ := ShortCycleReductions.midpointProjection_realizes ends
    Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective dis distinct adj
    (fun hc => avoid ⟨2,le_rfl,hc⟩)
  refine ⟨_,edges,?_,?_,ShortCycleReductions.noPowerCycle_of_subdivision_embedding f inj avoid⟩
  · intro a
    rw [deg]
    let g (b : {b : B // a ∈ Sym2.mk (ends b)}) : J.neighborSet a.val :=
      ⟨b.val.val,by
        obtain ⟨m,hm⟩ := b
        change J.Adj a.val m.val
        rcases Sym2.mem_iff.mp hm with h|h
        · rw [h]; exact (adj m).1
        · rw [h]; exact (adj m).2⟩
    have mono := Nat.card_le_card_of_injective g (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : J.neighborSet a.val => z.val) h)))
    simpa only [Nat.card_eq_fintype_card,J.card_neighborSet_eq_degree] using mono
  · intro t ht
    obtain ⟨x,p,cyc,len⟩ := ShortCycleReductions.cycleLength_double_in_subdivision ht
    exact ⟨f x,p.map f,cyc.map inj,(Walk.length_map ..).trans len⟩

/-- The many-degree-two branch yields a projection of average degree
strictly above five. The allowance 29/400 for unusable midpoints is
the exact margin from the two density inequalities. -/
theorem dense_high_vertex_projection {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (minimum : ∀ v, 2 ≤ J.degree v) (avoid : ¬ HasPowerCycle J)
    (density : 3*Fintype.card V ≤ 2*J.edgeFinset.card)
    (many : 49*J.edgeFinset.card < 100*(Finset.univ.filter fun v => J.degree v = 2).card)
    (loss : 400*(Finset.univ.filter fun y => J.degree y = 2 ∧
      ∃ z, J.Adj y z ∧ J.degree z = 2).card ≤ 29*Fintype.card V) :
    ∃ P : SimpleGraph {v : V // 3 ≤ J.degree v},
      5*Nat.card {v : V // 3 ≤ J.degree v} < 2*Nat.card P.edgeSet ∧
      (∀ a, Nat.card (P.neighborSet a) ≤ J.degree a.val) ∧
      (∀ t, HasCycleLength P t → HasCycleLength J (2*t)) ∧ ¬ HasPowerCycle P := by
  classical
  obtain ⟨P,edges,degree,lift,free⟩ := high_vertex_projection J avoid
  refine ⟨P,?_,degree,lift,free⟩
  rw [edges]
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have classes (y : V) : (if 3 ≤ J.degree y then 1 else 0) + (if J.degree y = 2 then 1 else 0) = (1:ℕ) := by
    have := minimum y
    split <;> split <;> omega
  have midpoints (y : V) :
      (if J.degree y = 2 ∧ (∀ w, J.Adj y w → 3 ≤ J.degree w) then 1 else 0) +
      (if J.degree y = 2 ∧ (∃ z, J.Adj y z ∧ J.degree z = 2) then 1 else 0) =
      (if J.degree y = 2 then 1 else 0 : ℕ) := by
    by_cases two : J.degree y = 2
    · by_cases bad : ∃ z, J.Adj y z ∧ J.degree z = 2
      · obtain ⟨z,hz,dz⟩ := bad
        have no : ¬ ∀ w, J.Adj y w → 3 ≤ J.degree w := fun h => by have := h z hz; omega
        simp [two,no,show ∃ z, J.Adj y z ∧ J.degree z = 2 from ⟨z,hz,dz⟩]
      · have good : ∀ w, J.Adj y w → 3 ≤ J.degree w := by
          intro w hw
          have ne : J.degree w ≠ 2 := fun h => bad ⟨w,hw,h⟩
          have := minimum w
          omega
        rw [if_pos ⟨two,good⟩,if_neg (fun h => bad h.2),if_pos two]
    · simp [two]
  have all := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => classes v)
  have mids := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => midpoints v)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one] at all mids
  omega

/-- The two-vertex instance of the maximizer's incidence inequality
excludes adjacent degree-two vertices as soon as its coefficient exceeds 3/2. -/
theorem separated_of_incidence (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (c : ℝ) (large : 3/2 < c)
    (inc : ∀ S ⊆ H, c*S.card ≤ ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) :
    let J := G.induce (H : Set V)
    ∀ a b, J.Adj a b → J.degree a = 2 → J.degree b ≠ 2 := by
  classical
  intro J a b ab da db
  let S : Finset V := {a.val,b.val}
  have ne : a.val ≠ b.val := fun eq => ab.ne (Subtype.ext eq)
  have sub : S ⊆ H := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact a.property
    · exact (Finset.mem_singleton.mp h) ▸ b.property
  have size : S.card = 2 := Finset.card_pair ne
  let stars := J.incidenceFinset a ∪ J.incidenceFinset b
  have overlap : 0 < (J.incidenceFinset a ∩ J.incidenceFinset b).card := Finset.card_pos.mpr
    ⟨s(a,b),Finset.mem_inter.mpr ⟨(J.mem_incidenceFinset ..).mpr ⟨ab,Sym2.mem_mk_left ..⟩,
      (J.mem_incidenceFinset ..).mpr ⟨ab,Sym2.mem_mk_right ..⟩⟩⟩
  have count := Finset.card_union_add_card_inter (J.incidenceFinset a) (J.incidenceFinset b)
  rw [J.card_incidenceFinset_eq_degree,J.card_incidenceFinset_eq_degree,da,db] at count
  have few : stars.card ≤ 3 := by dsimp [stars]; omega
  have cover : insideEdges G H ⊆ insideEdges G (H \ S) ∪ stars.image (Sym2.map Subtype.val) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨edge,pair⟩ := Finset.mem_inter.mp he
      obtain ⟨hx,hy⟩ := Finset.mk_mem_sym2_iff.mp pair
      let u : ↥H := ⟨x,hx⟩
      let v : ↥H := ⟨y,hy⟩
      by_cases hit : x ∈ S ∨ y ∈ S
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨s(u,v),?_,rfl⟩
        have rel : J.Adj u v := G.mem_edgeFinset.mp edge
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hit
        rcases hit with (h|h)|(h|h)
        · exact Finset.mem_union_left _ ((J.mem_incidenceFinset ..).mpr ⟨rel,Sym2.mem_iff.mpr (Or.inl (Subtype.ext h.symm))⟩)
        · exact Finset.mem_union_right _ ((J.mem_incidenceFinset ..).mpr ⟨rel,Sym2.mem_iff.mpr (Or.inl (Subtype.ext h.symm))⟩)
        · exact Finset.mem_union_left _ ((J.mem_incidenceFinset ..).mpr ⟨rel,Sym2.mem_iff.mpr (Or.inr (Subtype.ext h.symm))⟩)
        · exact Finset.mem_union_right _ ((J.mem_incidenceFinset ..).mpr ⟨rel,Sym2.mem_iff.mpr (Or.inr (Subtype.ext h.symm))⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨edge,Finset.mk_mem_sym2_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hx,fun h => hit (Or.inl h)⟩,Finset.mem_sdiff.mpr ⟨hy,fun h => hit (Or.inr h)⟩⟩⟩)
  have bound := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (Finset.card_image_le.trans few) _))
  have realBound : ((insideEdges G H).card : ℝ) ≤ (insideEdges G (H \ S)).card + 3 := by exact_mod_cast bound
  have lower := inc S sub
  rw [size] at lower
  norm_num at lower
  linarith

/-- In case B the degree cost of X is measured in the ambient graph.
All girths and the degree bound in the projection conclusion are likewise
relative to that graph. -/
theorem dense_projection_after_deletion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minG : ∀ v, 2 ≤ G.degree v) (avoid : ¬ HasPowerCycle G)
    (separated : ∀ a b, G.Adj a b → G.degree a = 2 → G.degree b ≠ 2)
    (X : Finset V) (C : PeeledCore (G.induce (↑X : Set V)ᶜ)) [Fintype C.Vertex]
    (density : 3*Fintype.card C.Vertex ≤ 2*Nat.card C.graph.edgeSet)
    (many : 49*Nat.card C.graph.edgeSet <
      100*(Finset.univ.filter fun v => C.graph.degree v = 2).card)
    (budget : 2400*(∑ v ∈ X, G.degree v) ≤ 29*Fintype.card C.Vertex) :
    ∃ P : SimpleGraph {v : C.Vertex // 3 ≤ C.graph.degree v},
      5*Nat.card {v : C.Vertex // 3 ≤ C.graph.degree v} < 2*Nat.card P.edgeSet ∧
      (∀ a, Nat.card (P.neighborSet a) ≤ G.degree (C.inclusion a.val).val) ∧
      G.girth ≤ 2*P.girth ∧ ¬ HasPowerCycle P := by
  classical
  let i : C.graph ↪g G := C.inclusion.trans (SimpleGraph.Embedding.induce (G := G) (↑X : Set V)ᶜ)
  have liftJ {t} (h : HasCycleLength C.graph t) : HasCycleLength G t := by
    obtain ⟨v,p,cyc,len⟩ := h
    exact ⟨i v,p.map i.toHom,cyc.map i.injective,(Walk.length_map ..).trans len⟩
  have free : ¬ HasPowerCycle C.graph := fun ⟨k,hk,cyc⟩ => avoid ⟨k,hk,liftJ cyc⟩
  have minJ (v : C.Vertex) : 2 ≤ C.graph.degree v := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using C.minDegree v
  have bad := bad_midpoints_after_deletion G minG separated X C
  rw [coreEdgeCount] at density many
  obtain ⟨P,dense,deg,lift,freeP⟩ := dense_high_vertex_projection C.graph minJ free density many (by omega)
  refine ⟨P,dense,?_,?_,freeP⟩
  · intro a
    have hi := Fintype.card_le_of_injective _ (i.mapNeighborSet a.val).injective
    simp only [card_neighborSet_eq_degree] at hi
    exact (deg a).trans hi
  · obtain ⟨D⟩ := exists_peeledCore P
    letI := D.finite_vertex
    letI : Fintype D.Vertex := Fintype.ofFinite _
    letI := D.nonempty_of_positive_excess (by omega)
    have cyc : ¬ P.IsAcyclic := fun h => not_acyclic_of_min_two (G := D.graph)
      (fun v => by simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using D.minDegree v)
      (h.embedding D.inclusion)
    obtain ⟨v,p,hp,len⟩ := P.exists_girth_eq_length.mpr cyc
    obtain ⟨w,q,hq,hlen⟩ := liftJ (lift P.girth ⟨v,p,hp,len.symm⟩)
    exact (G.girth_le_length hq).trans_eq hlen

/-- Uniformly in the forbidden set, a linear-size core absorbs the entire
degree cost required by the many-degree-two projection theorem. -/
theorem eventual_midpoint_budget (b D : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Finset V) (n : ℕ), m₀ ≤ Fintype.card V → (∀ v, G.degree v ≤ b) →
      Fintype.card V ≤ D*n →
      (X.card : ℝ) ≤ Real.exp (C*(Real.logb 2 (scale (Fintype.card V)))^8) →
      2400*(∑ v ∈ X, G.degree v) ≤ 29*n := by
  have h := eventual_deletion_budget C (2400*(b+1)*(D+1)) hC (by positivity)
  obtain ⟨m₀,hm⟩ := Filter.eventually_atTop.1 h
  refine ⟨m₀,?_⟩
  intro V _ G _ X n big deg linear small
  have hx := (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (2400*((b:ℝ)+1)*(D+1)))).trans (hm _ big)
  have nx : 2400*(b+1)*(D+1)*X.card ≤ D*n := by
    exact_mod_cast hx.trans (by exact_mod_cast linear : (Fintype.card V : ℝ) ≤ ((D*n : ℕ):ℝ))
  have costs := Finset.sum_le_sum (s := X) (fun v _ => deg v)
  simp only [Finset.sum_const,smul_eq_mul] at costs
  have bound : (D+1)*(2400*(X.card*b)) ≤ (D+1)*n := by
    calc
      _ ≤ 2400*(b+1)*(D+1)*X.card := by nlinarith
      _ ≤ D*n := nx
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have reduced := Nat.le_of_mul_le_mul_left bound
  omega

set_option exponentiation.threshold 512 in
/-- A single surplus and vertex-deletion budget gives a uniform bound
on cycle length after every allowed deletion, for cases A and C. -/
theorem short_cycle_after_small_deletion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b k budget M : ℕ) (hk : 0 < k) (hb : 0 < b)
    (cap : ∀ v, G.degree v ≤ b) (avoid : ¬ HasPowerCycle G)
    (room : Fintype.card V+k+b*budget ≤ G.edgeFinset.card)
    (density : 6*Fintype.card V ≤ 5*k ∨ (b ≤ 3 ∧ 49*Fintype.card V ≤ 100*k))
    (threshold : 2^(2^(400:ℕ)) ≤ M) (large : b*M ≤ 2*k)
    (X : Finset V) (small : X.card ≤ budget) :
    ∃ t ≤ ⌈200000 * Real.logb 2 (Real.logb 2 (15*(((b+1)*Fintype.card V : ℕ):ℝ)))⌉₊,
      HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t := by
  classical
  let S := (↑X : Set V)ᶜ
  obtain ⟨C,non,surplus,scaleBound,order⟩ := core_after_deletion G X b k hk cap
    ((Nat.add_le_add_left (Nat.mul_le_mul_left b small) _).trans room)
  letI := C.finite_vertex
  letI : Fintype C.Vertex := Fintype.ofFinite _
  letI := non
  let i : C.graph ↪g G := C.inclusion.trans (SimpleGraph.Embedding.induce (G := G) S)
  have minJ (v : C.Vertex) : 2 ≤ C.graph.degree v := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using C.minDegree v
  have maxJ (v : C.Vertex) : C.graph.degree v ≤ b := by
    have bound := Fintype.card_le_of_injective _ (i.mapNeighborSet v).injective
    simp only [card_neighborSet_eq_degree] at bound
    exact bound.trans (cap _)
  have free : ¬ HasPowerCycle C.graph := by
    rintro ⟨j,hj,v,p,cyc,len⟩
    exact avoid ⟨j,hj,i v,p.map i.toHom,cyc.map i.injective,(Walk.length_map ..).trans len⟩
  have msize : M ≤ Nat.card C.Vertex := Nat.le_of_mul_le_mul_left
    (large.trans ((Nat.le_add_right ..).trans scaleBound)) hb
  rw [Nat.card_eq_fintype_card] at msize order surplus
  rw [coreEdgeCount] at surplus
  have dense : 22*Fintype.card C.Vertex ≤ 10*C.graph.edgeFinset.card ∨
      ((∀ v, C.graph.degree v = 2 ∨ C.graph.degree v = 3) ∧
      149*Fintype.card C.Vertex ≤ 100*C.graph.edgeFinset.card) := by
    clear threshold
    rcases density with first|⟨three,second⟩
    · left; omega
    · right; exact ⟨fun v => by have := minJ v; have := maxJ v; omega,by omega⟩
  obtain ⟨t,⟨v,p,cyc,len⟩,bound⟩ := short_cycle_of_core_density C.graph b minJ maxJ dense (threshold.trans msize) free
  have mono := Nat.mul_le_mul_left (b+1) order
  have pos : 0 < (b+1)*Fintype.card C.Vertex := Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
  have realPos : (1:ℝ) ≤ (((b+1)*Fintype.card C.Vertex : ℕ):ℝ) := by exact_mod_cast pos
  have realMono : (((b+1)*Fintype.card C.Vertex : ℕ):ℝ) ≤ (((b+1)*Fintype.card V : ℕ):ℝ) := by exact_mod_cast mono
  refine ⟨t,bound.le.trans (Nat.ceil_mono ?_),?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.logb_le_logb_of_le (by norm_num) (Real.logb_pos (by norm_num) (by linarith only [realPos]))
    apply Real.logb_le_logb_of_le (by norm_num) (by linarith only [realPos])
    linarith only [realMono]
  · have eq : ((Finset.univ \ X : Finset V) : Set V) = (↑X : Set V)ᶜ := by ext; simp
    rw [eq]
    exact ⟨C.inclusion v,p.map C.inclusion.toHom,cyc.map C.inclusion.injective,(Walk.length_map ..).trans len⟩

end Erdos64.FixedOrdinaryGirth
