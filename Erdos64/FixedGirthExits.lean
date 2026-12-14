import Erdos64.FixedGirthChains
import Erdos64.FiberGirth
import Erdos64.FixedGirthBalls
import Mathlib.Data.ZMod.Basic

namespace Erdos64.FixedOrdinaryGirth

/-- If both candidate shifts miss, each marked point is followed at the
shifted position by two unmarked points. A consecutive pair of marks
would then force three consecutive unmarked positions. Hence the two
translated copies of B are disjoint from each other as well as from B. -/
theorem consecutive_shift_hits {t : ℕ} [NeZero t] (B : Finset (ZMod t))
    (dense : t < 3*B.card)
    (runs : ∀ x : ZMod t, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) (k : ZMod t) :
    ∃ x ∈ B, x+k ∈ B ∨ x+k+1 ∈ B := by
  classical
  by_contra! miss
  have apart {x : ZMod t} (hx : x ∈ B) (hnext : x+1 ∈ B) : False := by
    obtain h|h|h := runs (x+k)
    · exact (miss x hx).1 h
    · exact (miss x hx).2 h
    · apply (miss (x+1) hnext).2
      convert h using 1 <;> ring_nf
  let U := B.image (fun x => x+k)
  let W := B.image (fun x => x+k+1)
  have bu : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (miss x hx).1 hz
  have bw : Disjoint B W := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (miss x hx).2 hz
  have uw : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro z hu hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hw
    have next : y+1 = x := add_right_cancel (show y+1+k = x+k by linear_combination eq)
    exact apart hy (next ▸ hx)
  have bound := Finset.card_le_univ ((B ∪ U) ∪ W)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨bw,uw⟩),
    Finset.card_union_of_disjoint bu,ZMod.card] at bound
  have ucard : U.card = B.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
  have wcard : W.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel (add_right_cancel h))
  omega

/-- For an odd circumference the complementary arcs differ by one. For
an even circumference the two available differences are two and four. -/
theorem adjustable_exit_pair {t : ℕ} [NeZero t] (B : Finset (ZMod t)) (long : 6 ≤ t)
    (dense : 49*t ≤ 100*B.card)
    (runs : ∀ x : ZMod t, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) :
    ∃ x ∈ B, ∃ d : ℕ, 0 < d ∧ d < t ∧ x+d ∈ B ∧
      (d+1 = t-d ∨ t-d+1 = d ∨ t-d+2 = d ∨ t-d+4 = d) := by
  let k := t/2 + (if t%2 = 0 then 1 else 0)
  obtain ⟨x,hx,h|h⟩ := consecutive_shift_hits B (by omega) runs (k : ZMod t)
  · refine ⟨x,hx,k,?_,?_,h,?_⟩ <;> dsimp [k] <;> split <;> omega
  · refine ⟨x,hx,k+1,?_,?_,by simpa [Nat.cast_add,add_assoc] using h,?_⟩ <;>
      dsimp [k] <;> split <;> omega

/-- Cutting a simple cycle at a specified interior index gives two actual
simple paths to the same vertex, with the prescribed complementary lengths. -/
theorem complementary_cycle_paths_on_cycle {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (cycle : p.IsCycle) {d : ℕ} (pos : 0 < d) (inside : d < p.length) :
    ∃ a b : G.Walk v (p.getVert d), a.IsPath ∧ b.IsPath ∧
      a.length = d ∧ b.length = p.length-d ∧ a.support ⊆ p.support ∧ b.support ⊆ p.support := by
  classical
  have arcTo {q : G.Walk v v} (hq : q.IsCycle) {i : ℕ} (hi : 0 < i) (hl : i < q.length)
      {w : V} (eq : q.getVert i = w) : ∃ a : G.Walk v w, a.IsPath ∧ a.length = i ∧ a.support ⊆ q.support := by
    have mem : w ∈ q.support := eq ▸ q.getVert_mem_support i
    have ne : w ≠ v := by
      intro same
      have zero := hq.getVert_injOn' (x₁ := i) (x₂ := 0)
        (by change i ≤ q.length-1; omega) (by change 0 ≤ q.length-1; omega)
        (by simpa using eq.trans same)
      omega
    have short := q.length_takeUntil_lt mem ne
    refine ⟨q.takeUntil w mem,hq.isPath_takeUntil mem,?_,q.support_takeUntil_subset mem⟩
    exact hq.getVert_injOn' (by change _ ≤ q.length-1; omega) (by change i ≤ q.length-1; omega)
      ((q.getVert_length_takeUntil mem).trans eq.symm)
  obtain ⟨a,ha,la,sa⟩ := arcTo cycle pos inside rfl
  obtain ⟨b,hb,lb,sb⟩ := arcTo cycle.reverse (i := p.length-d) (by omega)
    (by rw [SimpleGraph.Walk.length_reverse]; omega)
    (by rw [SimpleGraph.Walk.getVert_reverse,show p.length-(p.length-d) = d by omega])
  exact ⟨a,b,ha,hb,la,lb,sa,fun x hx => by simpa using sb hx⟩

theorem complementary_cycle_paths {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (cycle : p.IsCycle) {d : ℕ} (pos : 0 < d) (inside : d < p.length) :
    ∃ a b : G.Walk v (p.getVert d), a.IsPath ∧ b.IsPath ∧
      a.length = d ∧ b.length = p.length-d := by
  obtain ⟨a,b,ha,hb,la,lb,_,_⟩ := complementary_cycle_paths_on_cycle p cycle pos inside
  exact ⟨a,b,ha,hb,la,lb⟩

/-- A shortest of the two arcs to a cycle vertex uses only cycle vertices. -/
theorem short_cycle_arc {V : Type*} {G : SimpleGraph V} {v w : V} (c : G.Walk v v)
    (cycle : c.IsCycle) (hit : w ∈ c.support) :
    ∃ a : G.Walk v w, a.IsPath ∧ a.length ≤ c.length/2 ∧ a.support ⊆ c.support := by
  by_cases eq : w = v
  · subst w
    exact ⟨.nil,by simp,by simp,by simpa using c.start_mem_support⟩
  obtain ⟨i,wi,hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hit
  have pos : 0 < i := by
    by_contra! zero
    have : i = 0 := by omega
    exact eq (by simpa [this] using wi.symm)
  have lt : i < c.length := by
    by_contra! ge
    have : i = c.length := by omega
    exact eq (by simpa [this] using wi.symm)
  subst w
  obtain ⟨a,b,ha,hb,la,lb,sa,sb⟩ := complementary_cycle_paths_on_cycle c cycle pos lt
  by_cases shorter : i ≤ c.length/2
  · exact ⟨a,ha,by omega,sa⟩
  · exact ⟨b,hb,by omega,sb⟩

/-- A short simple path that starts with an exit edge cannot return to
the cycle: the prefix to the return and the shorter cycle arc would have
total length below the girth, hence would be the same path. -/
theorem exit_path_avoids_cycle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (c : G.Walk u u) (cycle : c.IsCycle) (outside : v ∉ c.support)
    (edge : G.Adj u v) (q : G.Walk v w) (path : (q.cons edge).IsPath)
    (short : q.length+1+c.length/2 < G.girth) :
    ∀ x ∈ q.support, x ∉ c.support := by
  classical
  intro x hx hit
  obtain ⟨arc,ha,la,sa⟩ := short_cycle_arc c cycle hit
  let cut := q.takeUntil x hx
  have hp := (SimpleGraph.Walk.cons_isPath_iff ..).mp path
  have simple : (cut.cons edge).IsPath := (SimpleGraph.Walk.cons_isPath_iff ..).mpr
    ⟨hp.1.takeUntil hx,fun h => hp.2 (q.support_takeUntil_subset hx h)⟩
  have len : cut.length ≤ q.length := q.length_takeUntil_le hx
  have eq := eq_of_isPath_of_length_add_lt_girth simple ha (by
    rw [SimpleGraph.Walk.length_cons]; omega)
  apply outside
  apply sa
  rw [← eq]
  exact List.mem_cons_of_mem _ cut.start_mem_support

/-- Starting with the prescribed exit edge, continue for n more steps.
The degree assumption is local to the n-step neighborhood on its far side. -/
theorem extend_exit_edge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (edge : G.Adj u v) (n : ℕ)
    (degree : ∀ w, ∀ q : G.Walk v w, q.length < n → 2 ≤ G.degree w) :
    ∃ w, ∃ q : G.Walk u w, q.length = n+1 ∧ q.getVert 1 = v ∧
      ∀ i, i+2 ≤ q.length → q.getVert i ≠ q.getVert (i+2) := by
  classical
  induction n generalizing u v with
  | zero =>
    exact ⟨v,.cons edge .nil,by simp,by simp,fun i hi => by simp at hi⟩
  | succ n ih =>
    have two := degree v .nil (by simp)
    have other : ∃ z, G.Adj v z ∧ z ≠ u := by
      by_contra! only
      have sub : G.neighborFinset v ⊆ {u} := by
        intro z hz
        exact Finset.mem_singleton.mpr (only z ((G.mem_neighborFinset ..).mp hz))
      have lim := Finset.card_le_card sub
      rw [G.card_neighborFinset_eq_degree,Finset.card_singleton] at lim
      omega
    obtain ⟨z,vz,zu⟩ := other
    have localDeg (w) (q : G.Walk z w) (short : q.length < n) : 2 ≤ G.degree w :=
      degree w (.cons vz q) (by simpa using short)
    obtain ⟨w,q,len,first,nb⟩ := ih vz localDeg
    refine ⟨w,.cons edge q,by simp [len],by simp,?_⟩
    intro i hi
    cases i with
    | zero => simpa [SimpleGraph.Walk.getVert_cons_succ,first] using zu.symm
    | succ i =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      exact nb i (by omega)

open SimpleGraph in
/-- Up to half the girth every branch walk is simple, and two branch
walks from the same root that end at the same vertex coincide. -/
theorem exit_branch_unique {V : Type*} {G : SimpleGraph V} {u w : V}
    (p q : G.Walk u w) (r : ℕ) (small : 2*r < G.girth)
    (lp : p.length ≤ r) (lq : q.length ≤ r)
    (np : ∀ i, i+2 ≤ p.length → p.getVert i ≠ p.getVert (i+2))
    (nq : ∀ i, i+2 ≤ q.length → q.getVert i ≠ q.getVert (i+2)) : p = q :=
  eq_of_isPath_of_length_add_lt_girth
    (FiberCollision.path_of_no_reverse_lt_girth p np (by omega))
    (FiberCollision.path_of_no_reverse_lt_girth q nq (by omega)) (by omega)

/-- Every vertex of an allowed walk belongs to the final breadth-first
ball, even when the ambient graph contains edges leaving the allowed set. -/
theorem support_in_ball {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D Z : Finset V) {v w : V}
    (p : G.Walk v w) (r : ℕ) (start : v ∈ regionBall G D Z r)
    (safe : ∀ x ∈ p.support, x ∈ D) :
    p.support.toFinset ⊆ regionBall G D Z (r+p.length) := by
  classical
  induction p generalizing r with
  | nil => simpa using start
  | @cons v z w edge q ih =>
    have next : z ∈ regionBall G D Z (r+1) := by
      by_cases old : z ∈ regionBall G D Z r
      · exact Finset.mem_union_left _ old
      · have hz := safe z (by simp [q.start_mem_support])
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hz,old⟩,v,start,edge⟩)
    intro x hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with eq|rest
    · subst x
      exact regionBall_mono G D Z (Nat.le_add_right ..) start
    · have sub := ih (r+1) next (fun y hy => safe y (List.mem_cons_of_mem _ hy))
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using sub (List.mem_toFinset.mpr rest)

/-- The initial branch provides n+1 different seed vertices after
deleting its root. Only vertices reachable before depth n need degree two. -/
theorem exit_seed_ball {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (edge : G.Adj u v) (n : ℕ) (short : n+1 < G.girth)
    (degree : ∀ w, ∀ q : G.Walk v w, q.length < n → 2 ≤ G.degree w) :
    n+1 ≤ (regionBall G (Finset.univ.erase u) {v} n).card := by
  classical
  obtain ⟨w,p,len,first,nb⟩ := extend_exit_edge G edge n degree
  have path := FiberCollision.path_of_no_reverse_lt_girth p nb (len ▸ short)
  cases p with
  | nil => simp at len
  | @cons _ z _ h q =>
    have eq : z = v := by simpa using first
    subst z
    have simple := (SimpleGraph.Walk.cons_isPath_iff ..).mp path
    have qlen : q.length = n := by simpa using len
    have safe (x) (hx : x ∈ q.support) : x ∈ Finset.univ.erase u := by
      exact Finset.mem_erase.mpr ⟨fun eq => simple.2 (eq ▸ hx),Finset.mem_univ _⟩
    have sub := support_in_ball G (Finset.univ.erase u) {v} q 0
      (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,safe _ q.start_mem_support⟩) safe
    have count := Finset.card_le_card sub
    simpa [List.toFinset_card_of_nodup simple.1.support_nodup,SimpleGraph.Walk.length_support,qlen] using count

open SimpleGraph in
/-- The two balls grown from the outer ends of distinct exit edges in
the complement of the cycle are disjoint throughout the starting phase. -/
theorem separated_exit_balls {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w v z : V} (c : G.Walk u u) (cycle : c.IsCycle)
    (onCycle : w ∈ c.support) (distinct : u ≠ w) (left : G.Adj u v) (right : G.Adj w z)
    (r : ℕ) (short : 2*r+2+c.length/2 < G.girth) :
    let D := Finset.univ \ c.support.toFinset
    Disjoint (regionBall G D {v} r) (regionBall G D {z} r) := by
  classical
  intro D
  apply Finset.disjoint_left.mpr
  intro x hx hy
  let t : ↥D := ⟨x,regionBall_subset G D _ r hx⟩
  obtain ⟨a,av,p,hp⟩ := walk_to_regionBall G D {v} r t hx
  obtain ⟨b,bz,q,hq⟩ := walk_to_regionBall G D {z} r t hy
  have ea := Finset.mem_singleton.mp av
  have eb := Finset.mem_singleton.mp bz
  subst v
  subst z
  let mid := (p.append q.reverse).bypass
  let i := SimpleGraph.Embedding.induce (G := G) (D : Set V)
  let route := mid.map i.toHom
  have simple : route.IsPath := (Walk.map_isPath_iff_of_injective i.injective).mpr (p.append q.reverse).bypass_isPath
  have outside (y) (hy : y ∈ route.support) : y ∉ c.support := by
    rw [show route.support = mid.support.map Subtype.val from Walk.support_map ..] at hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact fun h => (Finset.mem_sdiff.mp v.property).2 (List.mem_toFinset.mpr h)
  have wr : w ∉ route.support := fun h => outside _ h onCycle
  have tailPath := (Walk.concat_isPath_iff right.symm).mpr ⟨simple,wr⟩
  have path : ((route.concat right.symm).cons left).IsPath := (Walk.cons_isPath_iff ..).mpr
    ⟨tailPath,by simpa [Walk.support_concat,distinct] using (fun h => outside u h c.start_mem_support : u ∉ route.support)⟩
  have len : route.length ≤ 2*r := by
    have bound := (p.append q.reverse).length_bypass_le
    rw [Walk.length_append,Walk.length_reverse] at bound
    dsimp [route]; rw [Walk.length_map]; exact bound.trans (by omega)
  have excluded := exit_path_avoids_cycle c cycle (outside _ route.start_mem_support) left
    (route.concat right.symm) path (by rw [Walk.length_concat]; omega)
  exact excluded w (Walk.end_mem_support _) onCycle

/-- Up to the starting radius the whole deleted cycle costs at most
one outside neighbor, the root of the chosen exit edge. -/
theorem exit_ball_loses_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : G.Walk u u) (cycle : c.IsCycle) (edge : G.Adj u v)
    (r : ℕ) (short : 2*r+2+c.length/2 < G.girth) :
    let D := Finset.univ \ c.support.toFinset
    let B := regionBall G D {v} r
    ((outsideNeighbors G Finset.univ B) ∩ c.support.toFinset).card ≤ 1 := by
  classical
  intro D B
  suffices sub : outsideNeighbors G Finset.univ B ∩ c.support.toFinset ⊆ {u} by
    simpa using Finset.card_le_card sub
  intro w hw
  obtain ⟨neighbor,onCycle⟩ := Finset.mem_inter.mp hw
  obtain ⟨z,inB,adj⟩ := (Finset.mem_filter.mp neighbor).2
  by_contra miss
  have ne : u ≠ w := fun eq => miss (Finset.mem_singleton.mpr eq.symm)
  have dis := separated_exit_balls G c cycle (List.mem_toFinset.mp onCycle) ne edge adj.symm r short
  have base : z ∈ regionBall G D {z} 0 :=
    Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,regionBall_subset G D {v} r inB⟩
  exact Finset.disjoint_left.mp dis inB (regionBall_mono G D {z} (Nat.zero_le r) base)

/-- The linear starting supply survives deletion of the entire cycle. -/
theorem exit_seed_off_cycle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : G.Walk u u) (cycle : c.IsCycle)
    (edge : G.Adj u v) (outside : v ∉ c.support) (n : ℕ) (short : n+1+c.length/2 < G.girth)
    (degree : ∀ w, ∀ q : G.Walk v w, q.length < n → 2 ≤ G.degree w) :
    n+1 ≤ (regionBall G (Finset.univ \ c.support.toFinset) {v} n).card := by
  classical
  obtain ⟨w,p,len,first,nb⟩ := extend_exit_edge G edge n degree
  have path := FiberCollision.path_of_no_reverse_lt_girth p nb (by omega)
  cases p with
  | nil => simp at len
  | @cons _ z _ h q =>
    have eq : z = v := by simpa using first
    subst z
    have qlen : q.length = n := by simpa using len
    have avoid := exit_path_avoids_cycle c cycle outside h q path (by omega)
    have safe (x) (hx : x ∈ q.support) : x ∈ Finset.univ \ c.support.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => avoid _ hx (List.mem_toFinset.mp h)⟩
    have sub := support_in_ball G _ {v} q 0
      (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,safe _ q.start_mem_support⟩) safe
    have simple := (SimpleGraph.Walk.cons_isPath_iff ..).mp path
    simpa [List.toFinset_card_of_nodup simple.1.support_nodup,SimpleGraph.Walk.length_support,qlen]
      using Finset.card_le_card sub

theorem restart_regionBall {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D Z : Finset V) (n r : ℕ) :
    regionBall G D (regionBall G D Z n) r = regionBall G D Z (n+r) := by
  induction r with
  | zero => exact Finset.inter_eq_left.mpr (regionBall_subset G D Z n)
  | succ r ih => rw [Nat.add_succ]; exact congrArg (fun S => S ∪ outsideNeighbors G D S) ih

/-- Once the initial linear supply reaches the two-neighbor threshold,
the ball in the cycle complement reaches any dyadic target in logarithmic
squared radius. The girth requirement is only on this finite radius. -/
theorem exit_ball_dyadic_growth_local {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : G.Walk u u) (cycle : c.IsCycle)
    (edge : G.Adj u v) (outside : v ∉ c.support) (n b h : ℕ)
    (short : 2*(n+1000*b*h*(h+2))+2+c.length/2 < G.girth)
    (degree : ∀ w, ∀ q : G.Walk v w, q.length < n → 2 ≤ G.degree w)
    (expand : ∀ r ≤ n+1000*b*h*(h+2), let S := regionBall G (Finset.univ \ c.support.toFinset) {v} r
      S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b)
    (two : ∀ r ≤ n+1000*b*h*(h+2), let S := regionBall G (Finset.univ \ c.support.toFinset) {v} r
      n+1 ≤ S.card → S.card < 2^h → 2 ≤ (outsideNeighbors G Finset.univ S).card) :
    2^h ≤ (regionBall G (Finset.univ \ c.support.toFinset) {v} (n+1000*b*h*(h+2))).card := by
  classical
  let D := Finset.univ \ c.support.toFinset
  let Z := regionBall G D {v} n
  have seed : n+1 ≤ Z.card := exit_seed_off_cycle G c cycle edge outside n (by omega) degree
  have start : (Z ∩ D).Nonempty := by
    rw [Finset.inter_eq_left.mpr (regionBall_subset G D {v} n)]
    exact Finset.card_pos.mp (Nat.zero_lt_succ n |>.trans_le seed)
  rw [← restart_regionBall]
  apply radius_to_dyadic_target_local G Finset.univ c.support.toFinset Z b h start
  · intro r bound
    simpa only [Z,D,restart_regionBall] using expand (n+r) (by omega)
  intro r B below clock
  have sub : Z ⊆ B := by
    change Z ⊆ regionBall G D Z r
    have init : regionBall G D Z 0 = Z := Finset.inter_eq_left.mpr (regionBall_subset G D {v} n)
    exact init.ge.trans (regionBall_mono G D Z (Nat.zero_le r))
  have sz := seed.trans (Finset.card_le_card sub)

  have phase := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega : B.card ≠ 0)).2 below
  have bound : r ≤ 1000*b*h*(h+2) := by
    apply clock.trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (show Nat.log 2 B.card+1 ≤ h by omega)) (show Nat.log 2 B.card+3 ≤ h+2 by omega)
  have localTwo := two (n+r) (by omega)
  rw [← restart_regionBall] at localTwo
  have enough : 2 ≤ (outsideNeighbors G Finset.univ B).card := localTwo sz below
  have miss := exit_ball_loses_one G c cycle edge (n+r) (by omega)
  change ((outsideNeighbors G Finset.univ (regionBall G D {v} (n+r))) ∩ c.support.toFinset).card ≤ 1 at miss
  rw [← restart_regionBall] at miss
  change ((outsideNeighbors G Finset.univ B) ∩ c.support.toFinset).card ≤ 1 at miss
  omega

theorem exit_ball_dyadic_growth {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : G.Walk u u) (cycle : c.IsCycle)
    (edge : G.Adj u v) (outside : v ∉ c.support) (n b h : ℕ)
    (short : 2*(n+1000*b*h*(h+2))+2+c.length/2 < G.girth)
    (degree : ∀ w, ∀ q : G.Walk v w, q.length < n → 2 ≤ G.degree w)
    (expand : ∀ S : Finset V, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b)
    (two : ∀ S : Finset V, n+1 ≤ S.card → S.card < 2^h → 2 ≤ (outsideNeighbors G Finset.univ S).card) :
    2^h ≤ (regionBall G (Finset.univ \ c.support.toFinset) {v} (n+1000*b*h*(h+2))).card :=
  exit_ball_dyadic_growth_local G c cycle edge outside n b h short degree
    (fun _ _ => expand _) (fun _ _ => two _)

private theorem two_neighbors_from_expansion {k b N : ℕ} (large : (500*b+1)^2 ≤ k)
    (expand : (2/1000 : ℝ)/Real.sqrt (scale k)*k ≤ (N:ℝ)*b) : 2 ≤ N := by
  have pos : 0 < k := (by positivity : 0 < (500*b+1)^2).trans_le large
  have binary : ∀ j : ℕ, 2*(j+1) ≤ 2^(j+1) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ']; omega
  have pow : 2*k ≤ 2^k := by obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'; exact binary j
  have sc : scale k ≤ (k:ℝ) := calc
    _ ≤ Real.logb 2 ((2:ℝ)^k) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast pow)
    _ = _ := by rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  have bound : (500*(b:ℝ)+1)^2 ≤ k := by exact_mod_cast large
  have sqrtK := Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have big : 500*(b:ℝ) < Real.sqrt k := by
    nlinarith [Real.sqrt_nonneg (k:ℝ)]
  have root := Real.sqrt_le_sqrt sc
  have sp := Real.sqrt_pos.mpr ((by norm_num : (0:ℝ) < 1).trans_le (scale_one_le pos))
  rw [div_mul_eq_mul_div,div_le_iff₀ sp] at expand
  by_contra! small
  have n1 : (N:ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
  have upper : (N:ℝ)*b*Real.sqrt (scale k) ≤ 1*b*Real.sqrt k := by gcongr
  have strict := mul_lt_mul_of_pos_right big (Real.sqrt_pos.mpr (by exact_mod_cast pos : (0:ℝ) < k))
  nlinarith only [expand,upper,strict,sqrtK]

/-- The required cubic seed size, with explicit starting threshold and
finite girth margin. The two-neighbor condition follows from expansion. -/
theorem cubic_exit_ball {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (c : G.Walk u u) (cycle : c.IsCycle)
    (edge : G.Adj u v) (outside : v ∉ c.support) (ℓ b : ℕ) :
    let n := (500*b+1)^2
    let h := Nat.clog 2 ((ℓ+2)^3)
    let r := n+1000*b*h*(h+2)
    2*r+2+c.length/2 < G.girth →
    (∀ w, ∀ q : G.Walk v w, q.length < n → 2 ≤ G.degree w) →
    (∀ S : Finset V, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
    (ℓ+2)^3 ≤ (regionBall G (Finset.univ \ c.support.toFinset) {v} r).card := by
  intro n h r short deg expand
  apply (Nat.le_pow_clog Nat.one_lt_two _).trans
  apply exit_ball_dyadic_growth G c cycle edge outside n b h short deg expand
  intro S enough cap
  have large : (500*b+1)^2 ≤ S.card := (Nat.le_succ n).trans enough
  exact two_neighbors_from_expansion large (expand S (Finset.card_pos.mp (by omega)) cap)

/-- The ambient expansion transfers to a set in an induced subgraph
whenever every ambient neighbor of that set lies inside the domain. -/
theorem induced_outer_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (S : Finset ↥D)
    (closed : ∀ a ∈ S, ∀ x, G.Adj a.val x → x ∈ D) :
    (outsideNeighbors G Finset.univ (S.image Subtype.val)).card ≤
      (outsideNeighbors (G.induce (D : Set V)) Finset.univ S).card := by
  classical
  let N := outsideNeighbors (G.induce (D : Set V)) Finset.univ S
  have sub : outsideNeighbors G Finset.univ (S.image Subtype.val) ⊆ N.image Subtype.val := by
    intro x hx
    obtain ⟨off,y,hy,edge⟩ := Finset.mem_filter.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    let z : ↥D := ⟨x,closed a ha x edge⟩
    have out : z ∉ S := fun hz => (Finset.mem_sdiff.mp off).2 (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩,a,ha,edge⟩,rfl⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

open SimpleGraph in
/-- Section III with both graphs explicit: use degree and small-set
expansion in G, but test the girth only in the induced neighborhood D. -/
theorem cubic_exit_ball_in_induced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) {u v : ↥D}
    (c : (G.induce (D : Set V)).Walk u u) (cycle : c.IsCycle)
    (edge : G.Adj u.val v.val) (outside : v ∉ c.support) (ℓ b : ℕ) :
    let n := (500*b+1)^2
    let h := Nat.clog 2 ((ℓ+2)^3)
    let r := n+1000*b*h*(h+2)
    2*r+2+c.length/2 < (G.induce (D : Set V)).girth →
    regionBall G Finset.univ {v.val} (r+1) ⊆ D →
    (∀ x, 2 ≤ G.degree x) →
    (∀ S : Finset V, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
    (ℓ+2)^3 ≤ (regionBall (G.induce (D : Set V)) (Finset.univ \ c.support.toFinset) {v} r).card := by
  classical
  intro n h r short collar minG expand
  let J := G.induce (D : Set V)
  let E : Finset ↥D := Finset.univ \ c.support.toFinset
  let i := SimpleGraph.Embedding.induce (G := G) (D : Set V)
  have closed {a : ↥D} (p : J.Walk v a) (len : p.length ≤ r) (x : V) (ax : G.Adj a.val x) : x ∈ D := by
    let q : G.Walk v.val x := (p.map i.toHom).concat ax
    have sub := support_in_ball G Finset.univ {v.val} q 0
      (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩) (fun y _ => Finset.mem_univ y)
    apply collar
    have bound : 0+q.length ≤ r+1 := by simpa [q] using len
    exact regionBall_mono G _ _ bound (sub (List.mem_toFinset.mpr q.end_mem_support))
  have deg (w : ↥D) (p : J.Walk v w) (len : p.length < n) : 2 ≤ J.degree w := by
    have near : p.length ≤ r := by dsimp [r]; omega
    let f (x : G.neighborSet w.val) : J.neighborSet w :=
      ⟨⟨x.val,closed p near x.val x.property⟩,x.property⟩
    have bound := Fintype.card_le_of_injective f (fun _ _ eq => Subtype.ext
      (congrArg (fun z : J.neighborSet w => z.val.val) eq))
    simp only [card_neighborSet_eq_degree] at bound
    exact (minG _).trans bound
  have localExpand (t) (le : t ≤ r) :
      let B := regionBall J E {v} t
      B.Nonempty → B.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale B.card)*B.card ≤ ((outsideNeighbors J Finset.univ B).card : ℝ)*b := by
    intro B non cap
    let S : Finset V := B.image Subtype.val
    have card : S.card = B.card := Finset.card_image_of_injective B (Subtype.val_injective : Function.Injective (Subtype.val : ↥D → V))
    have original := expand S (non.image _) (card ▸ cap)
    rw [card] at original
    apply original.trans
    gcongr
    exact induced_outer_count G D B (by
      intro a ha x ax
      let y : ↥E := ⟨a,regionBall_subset J E {v} t ha⟩
      obtain ⟨s,sv,p,len⟩ := walk_to_regionBall J E {v} t y ha
      have eq := Finset.mem_singleton.mp sv
      let q := p.map (SimpleGraph.Embedding.induce (G := J) (E : Set ↥D)).toHom
      apply closed (q.copy eq rfl) _ x ax
      simpa [q] using len.trans le)
  apply (Nat.le_pow_clog Nat.one_lt_two _).trans
  apply exit_ball_dyadic_growth_local J c cycle edge outside n b h short deg localExpand
  intro t le B sz cap
  exact two_neighbors_from_expansion ((Nat.le_succ n).trans sz)
    (localExpand t le (Finset.card_pos.mp ((Nat.zero_lt_succ n).trans_le sz)) cap)

end Erdos64.FixedOrdinaryGirth