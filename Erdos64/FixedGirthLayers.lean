import Erdos64.FixedGirthExits
import Erdos64.FixedGirthShortCycle

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- Two successive jumps by a factor greater than 3/2 more than double
the girth. Thus logarithmically many layers suffice. -/
theorem slow_girth_step (f : ℕ → ℕ) (K : ℕ) (pos : 0 < f 0)
    (last : f (2*(Nat.log 2 K+1)) ≤ K) :
    ∃ i < 2*(Nat.log 2 K+1), 2*f (i+1) ≤ 3*f i := by
  by_contra! jump
  let h := Nat.log 2 K+1
  have grow (j : ℕ) (small : j ≤ h) : 2^j ≤ f (2*j) := by
    induction j with
    | zero => simpa using pos
    | succ j ih =>
      have init := ih (by omega)
      have first := jump (2*j) (by change 2*j < 2*h; omega)
      have second := jump (2*j+1) (by change 2*j+1 < 2*h; omega)
      change 2 * f (2*j+2) > 3 * f (2*j+1) at second
      rw [pow_succ',Nat.mul_succ]
      omega
  have bound := (grow h le_rfl).trans last
  exact (Nat.lt_pow_succ_log_self Nat.one_lt_two K).not_ge bound

/-- A vertex outside the enlarged forbidden neighborhood has its entire
collar outside the original neighborhood. This holds for empty W as well. -/
theorem collar_of_outer_layer {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) (a s : ℕ) {y : V}
    (far : y ∉ regionBall G Finset.univ W (a+s)) :
    regionBall G Finset.univ {y} s ⊆ Finset.univ \ regionBall G Finset.univ W a := by
  intro x hit
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro near
  let v : ↥(Finset.univ : Finset V) := ⟨x,Finset.mem_univ _⟩
  obtain ⟨u,uy,p,short⟩ := walk_to_regionBall G Finset.univ {y} s v hit
  have eq := Finset.mem_singleton.mp uy
  have back := regionBall_follow_walk G Finset.univ W p.reverse a near
  rw [Walk.length_reverse] at back
  exact far (eq ▸ regionBall_mono G _ _ (Nat.add_le_add_left short a) back)

/-- Select an actual shortest cycle in the deeper induced graph. Its
length is at most 3/2 of the preceding girth and every vertex there
has a full ambient collar in the preceding domain. -/
theorem select_girth_layer {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) (a s K : ℕ) :
    let L (i : ℕ) := Finset.univ \ regionBall G Finset.univ W (a+i*s)
    let H (i : ℕ) := G.induce (L i : Set V)
    let I := 2*(Nat.log 2 K+1)
    (∀ i ≤ I, ∃ t ≤ K, HasCycleLength (H i) t) →
    ∃ i < I, ∃ x : ↥(L (i+1)), ∃ c : (H (i+1)).Walk x x,
      c.IsCycle ∧ c.length = (H (i+1)).girth ∧ 2*c.length ≤ 3*(H i).girth ∧
      (∀ y ∈ L (i+1), regionBall G Finset.univ {y} s ⊆ L i) := by
  classical
  intro L H I cycles
  have bounds (i) (le : i ≤ I) : 0 < (H i).girth ∧ (H i).girth ≤ K := by
    obtain ⟨t,cap,x,p,cyc,len⟩ := cycles i le
    have non : ¬ (H i).IsAcyclic := fun ac => ac p cyc
    exact ⟨(by have := (H i).three_le_girth non; omega),((H i).girth_le_length cyc).trans (len ▸ cap)⟩
  obtain ⟨i,step,slow⟩ := slow_girth_step (fun i => (H i).girth) K (bounds 0 (Nat.zero_le _)).1
    (bounds I le_rfl).2
  have pos := (bounds (i+1) (by omega)).1
  obtain ⟨x,c,cyc,len⟩ := (H (i+1)).exists_girth_eq_length.mpr
    (fun ac => pos.ne' ac.girth_eq_zero)
  refine ⟨i,step,x,c,cyc,len.symm,len ▸ slow,?_⟩
  intro y hy
  apply collar_of_outer_layer
  have far := (Finset.mem_sdiff.mp hy).2
  simpa [Nat.add_mul,Nat.add_assoc] using far

/-- An ambient edge joining vertices of a shortest cycle of an induced
subgraph cannot skip either of the two neighboring cycle positions. -/
theorem shortest_cycle_root_neighbors {V : Type*} {G : SimpleGraph V} {u w : V}
    (c : G.Walk u u) (cycle : c.IsCycle) (shortest : c.length = G.girth)
    (edge : G.Adj u w) (member : w ∈ c.support) :
    w = c.getVert 1 ∨ w = c.getVert (c.length-1) := by
  obtain ⟨i,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp member
  have pos : 0 < i := by
    by_contra! hi
    have zero : i = 0 := by omega
    exact edge.ne (by simpa [zero] using eq)
  have lt : i < c.length := by
    by_contra! hi
    have endpt : i = c.length := by omega
    exact edge.ne (by simpa [endpt] using eq)
  subst w
  by_cases last : i = c.length-1
  · exact Or.inr (congrArg c.getVert last)
  obtain ⟨a,_,ha,_,len,_,_,_⟩ := complementary_cycle_paths_on_cycle c cycle pos lt
  let direct := edge.toWalk
  have one : direct.length = 1 := rfl
  have same := eq_of_isPath_of_length_add_lt_girth ha (show direct.IsPath from Walk.IsPath.of_adj edge)
    (by omega)
  have index : i = 1 := by rw [same] at len; omega
  exact Or.inl (congrArg c.getVert index)

/-- Case C: ambient minimum degree three supplies an exit edge at each
choice of root of a shortest cycle in a deeper induced layer. -/
theorem exit_at_shortest_cycle_root {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) {u : ↥D} (c : (G.induce (D : Set V)).Walk u u)
    (cycle : c.IsCycle) (shortest : c.length = (G.induce (D : Set V)).girth)
    (deg : 3 ≤ G.degree u.val) :
    ∃ v, G.Adj u.val v ∧ v ∉ c.support.toFinset.image Subtype.val := by
  classical
  by_contra! noExit
  let a := (c.getVert 1).val
  let b := (c.getVert (c.length-1)).val
  have sub : G.neighborFinset u.val ⊆ {a,b} := by
    intro v hv
    have adj := (G.mem_neighborFinset ..).mp hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (noExit v adj)
    rcases shortest_cycle_root_neighbors c cycle shortest adj (List.mem_toFinset.mp hw) with h|h
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
  have limit := Finset.card_le_card sub
  have pair := Finset.card_insert_le a ({b} : Finset V)
  rw [G.card_neighborFinset_eq_degree] at limit
  simp only [Finset.card_singleton] at pair
  omega

/-- A bounded-degree neighborhood has at most |W|(b+1)^r vertices,
including when W is empty or only part of the graph is allowed. -/
theorem regionBall_card_upper {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D W : Finset V) (b : ℕ) (cap : ∀ x, G.degree x ≤ b) (r : ℕ) :
    (regionBall G D W r).card ≤ W.card*(b+1)^r := by
  classical
  induction r with
  | zero => simpa [regionBall] using Finset.card_le_card (Finset.inter_subset_left (s₁ := W) (s₂ := D))
  | succ r ih =>
    let B := regionBall G D W r
    have sub : outsideNeighbors G D B ⊆ B.biUnion (fun x => G.neighborFinset x) := by
      intro y hy
      obtain ⟨x,hx,xy⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset ..).mpr xy⟩
    have out : (outsideNeighbors G D B).card ≤ B.card*b := calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ ∑ x ∈ B, (G.neighborFinset x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ B, b := Finset.sum_le_sum (fun x _ => (G.card_neighborFinset_eq_degree x).le.trans (cap x))
      _ = _ := by simp
    calc
      _ ≤ B.card+(outsideNeighbors G D B).card := Finset.card_union_le ..
      _ ≤ B.card*(b+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ _ := by simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_right (b+1) ih

/-- One deletion estimate at the largest neighborhood size supplies the
short-cycle hypotheses in all layers simultaneously. -/
theorem select_layer_from_deletion_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (a s K b budget : ℕ)
    (cap : ∀ x, G.degree x ≤ b) (room : W.card*(b+1)^(a+2*(Nat.log 2 K+1)*s) ≤ budget)
    (short : ∀ X : Finset V, X.card ≤ budget →
      ∃ t ≤ K, HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t) :
    let L (i : ℕ) := Finset.univ \ regionBall G Finset.univ W (a+i*s)
    let H (i : ℕ) := G.induce (L i : Set V)
    ∃ i < 2*(Nat.log 2 K+1), ∃ x : ↥(L (i+1)), ∃ c : (H (i+1)).Walk x x,
      c.IsCycle ∧ c.length = (H (i+1)).girth ∧ 2*c.length ≤ 3*(H i).girth ∧
      (∀ y ∈ L (i+1), regionBall G Finset.univ {y} s ⊆ L i) := by
  apply select_girth_layer
  intro i le
  apply short
  apply (regionBall_card_upper G Finset.univ W b cap _).trans
  apply LE.le.trans _ room
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))

set_option exponentiation.threshold 512 in
/-- Apply the uniform short-cycle theorem to all concentric deletions.
No separate per-layer cycle assumption remains in cases A and C. -/
theorem select_layer_of_surplus {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Finset V) (a s b k budget M : ℕ)
    (hk : 0 < k) (hb : 0 < b) (cap : ∀ v, G.degree v ≤ b) (free : ¬ HasPowerCycle G)
    (room : Fintype.card V+k+b*budget ≤ G.edgeFinset.card)
    (density : 6*Fintype.card V ≤ 5*k ∨ (b ≤ 3 ∧ 49*Fintype.card V ≤ 100*k))
    (threshold : 2^(2^(400:ℕ)) ≤ M) (large : b*M ≤ 2*k) :
    let K := ⌈200000*Real.logb 2 (Real.logb 2 (15*(((b+1)*Fintype.card V : ℕ):ℝ)))⌉₊
    let I := 2*(Nat.log 2 K+1)
    let L (i : ℕ) := Finset.univ \ regionBall G Finset.univ W (a+i*s)
    let H (i : ℕ) := G.induce (L i : Set V)
    W.card*(b+1)^(a+I*s) ≤ budget →
    ∃ i < I, ∃ x : ↥(L (i+1)), ∃ c : (H (i+1)).Walk x x,
      c.IsCycle ∧ c.length = (H (i+1)).girth ∧ 2*c.length ≤ 3*(H i).girth ∧
      (∀ y ∈ L (i+1), regionBall G Finset.univ {y} s ⊆ L i) := by
  classical
  intro K I L H fits
  exact select_layer_from_deletion_bound G W a s K b budget cap fits
    (short_cycle_after_small_deletion G b k budget M hk hb cap free room density threshold large)

private theorem rotate_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    (c : G.Walk u u) (hw : w ∈ c.support) : (c.rotate hw).length = c.length := by
  rw [Walk.rotate,Walk.length_append,add_comm,← Walk.length_append,Walk.take_spec]

private theorem rotate_vertices {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    (c : G.Walk u u) (hw : w ∈ c.support) : (c.rotate hw).support.toFinset = c.support.toFinset := by
  ext z
  simp only [List.mem_toFinset,← Walk.mem_verts_toSubgraph,Walk.toSubgraph_rotate]

/-- In case C all cycle positions have exits. Starting at any chosen
root, the position just beyond the halfway point gives the two required
arc lengths together with actual ambient exit edges at both ends. -/
theorem adjustable_shortest_cycle_exits {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) {u : ↥D}
    (c : (G.induce (D : Set V)).Walk u u) (cycle : c.IsCycle)
    (shortest : c.length = (G.induce (D : Set V)).girth) (long : 6 ≤ c.length)
    (minimum : ∀ a, 3 ≤ G.degree a) :
    ∃ w ∈ c.support, w ≠ u ∧ ∃ v z : V, G.Adj u.val v ∧ G.Adj w.val z ∧
      v ∉ c.support.toFinset.image Subtype.val ∧ z ∉ c.support.toFinset.image Subtype.val ∧
      ∃ a b : (G.induce (D : Set V)).Walk u w, a.IsPath ∧ b.IsPath ∧
        a.support ⊆ c.support ∧ b.support ⊆ c.support ∧ a.length+b.length = c.length ∧
        (a.length = b.length+1 ∨ a.length = b.length+2) := by
  classical
  let d := c.length/2+1
  have pos : 0 < d := Nat.succ_pos _
  have lt : d < c.length := by dsimp [d]; omega
  let w := c.getVert d
  have hw : w ∈ c.support := c.getVert_mem_support d
  have ne : w ≠ u := by
    intro same
    have eq := cycle.getVert_injOn' (x₁ := d) (x₂ := 0)
      (by change d ≤ c.length-1; omega) (by change 0 ≤ c.length-1; omega)
      (by simpa only [Walk.getVert_zero] using same)
    omega
  obtain ⟨v,uv,vo⟩ := exit_at_shortest_cycle_root G D c cycle shortest (minimum _)
  obtain ⟨z,wz,zo⟩ := exit_at_shortest_cycle_root G D (c.rotate hw) (cycle.rotate hw)
    ((rotate_length c hw).trans shortest) (minimum _)
  rw [rotate_vertices] at zo
  obtain ⟨a,b,ha,hb,la,lb,sa,sb⟩ := complementary_cycle_paths_on_cycle c cycle pos lt
  refine ⟨w,hw,ne,v,z,uv,wz,vo,zo,a,b,ha,hb,sa,sb,by omega,?_⟩
  dsimp [d] at la lb
  omega

private theorem ball_from_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (adj : G.Adj u v) (s : ℕ) :
    regionBall G Finset.univ {v} s ⊆ regionBall G Finset.univ {u} (s+1) := by
  classical
  have step : v ∈ regionBall G Finset.univ {u} 1 := by
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    simp [regionBall,adj,adj.ne.symm]
  intro x hx
  let x' : ↥(Finset.univ : Finset V) := ⟨x,Finset.mem_univ _⟩
  obtain ⟨a,av,p,len⟩ := walk_to_regionBall G Finset.univ {v} s x' hx
  have start : a.val ∈ regionBall G Finset.univ {u} 1 := Finset.mem_singleton.mp av ▸ step
  exact regionBall_mono G _ _ (by omega : 1+p.length ≤ s+1) (regionBall_follow_walk G _ _ p 1 start)

/-- Assemble the two cubic starting balls in the preceding layer D.
The shortest cycle is taken in the deeper layer E; minimum degree and
expansion are taken in the ambient graph. -/
theorem paired_layer_exit_balls {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E D : Finset V) (sub : E ⊆ D)
    {u : ↥E} (c : (G.induce (E : Set V)).Walk u u) (cycle : c.IsCycle)
    (shortest : c.length = (G.induce (E : Set V)).girth) (long : 6 ≤ c.length)
    (minimum : ∀ x, 3 ≤ G.degree x) (ℓ b : ℕ) :
    let J := G.induce (D : Set V)
    let n := (500*b+1)^2
    let h := Nat.clog 2 ((ℓ+2)^3)
    let r := n+1000*b*h*(h+2)
    2*r+2+c.length/2 < J.girth →
    (∀ y ∈ E, regionBall G Finset.univ {y} (r+2) ⊆ D) →
    (∀ S : Finset V, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
    ∃ w ∈ c.support, w ≠ u ∧ ∃ v z : ↥D, G.Adj u.val v.val ∧ G.Adj w.val z.val ∧
      ∃ A B : Finset ↥D, Disjoint A B ∧ (ℓ+2)^3 ≤ A.card ∧ (ℓ+2)^3 ≤ B.card ∧
        A ⊆ regionBall J Finset.univ {v} r ∧ B ⊆ regionBall J Finset.univ {z} r ∧
        (∀ x ∈ A ∪ B, x.val ∉ c.support.toFinset.image Subtype.val) ∧
        ∃ p q : (G.induce (E : Set V)).Walk u w, p.IsPath ∧ q.IsPath ∧
          p.support ⊆ c.support ∧ q.support ⊆ c.support ∧ (p.length = q.length+1 ∨ p.length = q.length+2) := by
  classical
  intro J n h r short collar expand
  obtain ⟨w,hw,ne,v,z,uv,wz,vo,zo,p,q,hp,hq,sp,sq,_,gap⟩ :=
    adjustable_shortest_cycle_exits G E c cycle shortest long minimum
  let i : G.induce (E : Set V) ↪g J :=
    { toFun := fun x => ⟨x.val,sub x.property⟩
      inj' := fun _ _ eq => Subtype.ext (congrArg (fun y : ↥D => y.val) eq)
      map_rel_iff' := Iff.rfl }
  let C := c.map i.toHom
  have hc : C.IsCycle := cycle.map i.injective
  have len : C.length = c.length := Walk.length_map ..
  have liftCollar {x : ↥E} {y : V} (e : G.Adj x.val y) :
      regionBall G Finset.univ {y} (r+1) ⊆ D := (ball_from_neighbor G e (r+1)).trans (collar _ x.property)
  have mem {x : ↥E} {y : V} (e : G.Adj x.val y) : y ∈ D :=
    liftCollar e (regionBall_mono G _ _ (Nat.zero_le (r+1)) (by simp [regionBall]))
  let v' : ↥D := ⟨v,mem uv⟩
  let z' : ↥D := ⟨z,mem wz⟩
  have support (x : ↥D) : x ∈ C.support ↔ x.val ∈ c.support.toFinset.image Subtype.val := by
    change x ∈ (c.map i.toHom).support ↔ _
    rw [Walk.support_map]
    constructor
    · intro hit
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hit
      exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,rfl⟩
    · intro hit
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hit
      exact List.mem_map.mpr ⟨y,List.mem_toFinset.mp hy,Subtype.ext eq⟩
  have onC : i w ∈ C.support := (support _).mpr (Finset.mem_image.mpr ⟨w,List.mem_toFinset.mpr hw,rfl⟩)
  let allowed := Finset.univ \ C.support.toFinset
  have d2 (x : V) : 2 ≤ G.degree x := (by decide : 2 ≤ 3).trans (minimum x)
  have one := cubic_exit_ball_in_induced G D C hc (v := v') uv (fun m => vo ((support _).mp m)) ℓ b
    (by simpa only [len] using short) (liftCollar uv) d2 expand
  have outsideZ : z' ∉ (C.rotate onC).support := by
    intro hit
    have hz := List.mem_toFinset.mpr hit
    rw [rotate_vertices] at hz
    exact zo ((support _).mp (List.mem_toFinset.mp hz))
  have two := cubic_exit_ball_in_induced G D (C.rotate onC) (hc.rotate onC) (v := z') wz outsideZ ℓ b
    (by simpa only [rotate_length,len] using short) (liftCollar wz) d2 expand
  rw [rotate_vertices] at two
  have dis := separated_exit_balls J C hc onC (fun eq => ne (i.injective eq.symm))
    (v := v') (z := z') uv wz r (by simpa only [len] using short)
  refine ⟨w,hw,ne,v',z',uv,wz,_,_,dis,one,two,?_,?_,?_,p,q,hp,hq,sp,sq,gap⟩
  · exact regionBall_mono_allowed J (Finset.subset_univ allowed) _ _
  · exact regionBall_mono_allowed J (Finset.subset_univ allowed) _ _
  · intro x hx bad
    have inD : x ∈ allowed := (Finset.mem_union.mp hx).elim (fun h => regionBall_subset J allowed {v'} r h) (fun h => regionBall_subset J allowed {z'} r h)
    exact (Finset.mem_sdiff.mp inD).2 (List.mem_toFinset.mpr ((support _).mpr bad))

end Erdos64.FixedOrdinaryGirth