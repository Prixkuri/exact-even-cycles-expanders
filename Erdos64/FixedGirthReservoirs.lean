import Erdos64.FixedGirthLayers
import Erdos64.ShortCyclePacking

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- Part IV: reverse the connector from the first reservoir and append
either cycle arc. Each resulting simple path meets the two reservoirs
only at its ends. The connector contributes equally to both lengths. -/
theorem attach_reservoir_routes {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (E F₁ F₂ circle : Finset V) {u w z : ↥E} (q : (G.induce (E : Set V)).Walk u z)
    (path : q.IsPath) (zu : z.val ∈ F₁) (ww : w.val ∈ F₂) (ne : u ≠ w)
    (least : ∀ a : ↥E, a = u ∨ a = w → ∀ b : ↥E, b.val ∈ F₁ →
      ∀ p : (G.induce (E : Set V)).Walk a b, q.length ≤ p.length)
    (kept : ∀ x ∈ E, x ∈ circle → x = u.val ∨ x = w.val)
    (far : Disjoint F₁ circle) (safe : F₂ ⊆ E)
    (off : Disjoint F₂ (q.support.toFinset.image Subtype.val))
    (p₁ p₂ : G.Walk u.val w.val) (h₁ : p₁.IsPath) (h₂ : p₂.IsPath)
    (on₁ : ∀ x ∈ p₁.support, x ∈ circle) (on₂ : ∀ x ∈ p₂.support, x ∈ circle) :
    ∃ a b : G.Walk z.val w.val, a.IsPath ∧ b.IsPath ∧
      a.length = q.length+p₁.length ∧ b.length = q.length+p₂.length ∧
      ∀ x, x ∈ a.support ∨ x ∈ b.support →
        (x ∈ F₁ ↔ x = z.val) ∧ (x ∈ F₂ ↔ x = w.val) := by
  let i := SimpleGraph.Embedding.induce (G := G) (E : Set V)
  let Q := q.map i.toHom
  have projected {x} : x ∈ Q.support ↔ ∃ y ∈ q.support, y.val = x := by
    rw [show Q.support = q.support.map Subtype.val from Walk.support_map ..,List.mem_map]
  have noW : w ∉ q.support := by
    intro hit
    obtain ⟨j,hj,le⟩ := Walk.mem_support_iff_exists_getVert.mp hit
    have bound := least _ (Or.inr hj) z zu (q.drop j)
    rw [Walk.drop_length] at bound
    have zero : j = 0 := by omega
    exact ne (by simpa [zero] using hj)
  have endOnly {y : ↥E} (hit : y ∈ q.support) (inF : y.val ∈ F₁) : y = z := by
    obtain ⟨j,hj,le⟩ := Walk.mem_support_iff_exists_getVert.mp hit
    have bound := least u (Or.inl rfl) _ (hj ▸ inF) (q.take j)
    rw [Walk.take_length] at bound
    have last : j = q.length := by omega
    simpa [last] using hj.symm
  have noSecond {x} (hx : x ∈ Q.support) : x ∉ F₂ := by
    obtain ⟨y,hy,rfl⟩ := projected.mp hx
    exact fun inF => Finset.disjoint_left.mp off inF (Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,rfl⟩)
  have meet {x} (hx : x ∈ Q.support) (hc : x ∈ circle) : x = u.val := by
    obtain ⟨y,hy,rfl⟩ := projected.mp hx
    exact (kept _ y.property hc).resolve_right (fun eq => noW (Subtype.ext eq ▸ hy))
  have revPath : Q.reverse.IsPath := ((Walk.map_isPath_iff_of_injective i.injective).mpr path).reverse
  have route (p : G.Walk u.val w.val) (hp : p.IsPath) (onC : ∀ x ∈ p.support, x ∈ circle) :
      (Q.reverse.append p).IsPath :=
    HighEvenGirth.append_paths Q.reverse p revPath hp (fun x h h' => meet (by simpa using h) (onC _ h'))
  refine ⟨_,_,route p₁ h₁ on₁,route p₂ h₂ on₂,by simp [Q],by simp [Q],?_⟩
  intro x hit
  have split : x ∈ Q.support ∨ x ∈ circle := by
    rcases hit with ha|hb
    · exact (Walk.mem_support_append_iff .. |>.mp ha).imp (fun hh => by simpa using hh) (on₁ _)
    · exact (Walk.mem_support_append_iff .. |>.mp hb).imp (fun hh => by simpa using hh) (on₂ _)
  refine ⟨⟨?_,fun eq => eq ▸ zu⟩,⟨?_,fun eq => eq ▸ ww⟩⟩
  · intro h
    obtain hq|hc := split
    · obtain ⟨y,hy,rfl⟩ := projected.mp hq
      exact congrArg Subtype.val (endOnly hy h)
    · exact (Finset.disjoint_left.mp far h hc).elim
  · intro h
    obtain hq|hc := split
    · exact (noSecond hq h).elim
    · exact (kept _ (safe h) hc).resolve_left (fun eq =>
        noSecond (show u.val ∈ Q.support from Q.start_mem_support) (eq ▸ h))

/-- Once exploration has passed the bounded-degree neighborhood of the
circle, select a remote center and trim its unrestricted ball to the
first reservoir. Its internal diameter bound holds for any new root. -/
theorem rooted_remote_reservoir {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H circle explored : Finset V) (b k h R : ℕ) (hk : 0 < k)
    (cap : ∀ x, G.degree x ≤ b) (within : explored ⊆ H)
    (large : circle.card*(b+1)^(4*R) < explored.card)
    (target : k ≤ 2^h) (time : 1000*b*h*(h+2) ≤ R)
    (expand : ∀ S ⊆ H, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) :
    ∃ y ∈ explored, ∃ F ⊆ regionBall G H {y} R, F.card = k ∧ y ∈ F ∧
      Disjoint F (regionBall G H circle (3*R)) ∧
      ∀ z v : ↥F, ∃ p : (G.induce (F : Set V)).Walk z v, p.IsPath ∧ p.length ≤ 2*R := by
  classical
  have passed := (regionBall_card_upper G H circle b cap (4*R)).trans_lt large
  obtain ⟨y,hy,far⟩ := Finset.exists_mem_notMem_of_card_lt_card passed
  have first : (({y} : Finset V) ∩ (H \ ∅)).Nonempty := ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,by simpa using within hy⟩⟩
  have grow := radius_to_dyadic_target G H ∅ {y} b h first expand (by simp)
  simp only [Finset.sdiff_empty] at grow
  have size := target.trans (grow.trans (Finset.card_le_card (regionBall_mono G H {y} time)))
  exact ⟨y,hy,trim_rooted_ball_away_from_set G H circle ⟨y,within hy⟩ (3*R) R k
    (by change y ∉ regionBall G H circle (3*R+R); rwa [show 3*R+R = 4*R by omega]) hk size⟩

theorem remote_reservoir {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H circle explored : Finset V) (b k h R : ℕ) (hk : 0 < k)
    (cap : ∀ x, G.degree x ≤ b) (within : explored ⊆ H)
    (large : circle.card*(b+1)^(4*R) < explored.card)
    (target : k ≤ 2^h) (time : 1000*b*h*(h+2) ≤ R)
    (expand : ∀ S ⊆ H, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) :
    ∃ y ∈ explored, ∃ F ⊆ regionBall G H {y} R, F.card = k ∧
      Disjoint F (regionBall G H circle (3*R)) ∧
      ∀ z v : ↥F, ∃ p : (G.induce (F : Set V)).Walk z v, p.IsPath ∧ p.length ≤ 2*R := by
  obtain ⟨y,hy,F,sub,count,_,off,paths⟩ := rooted_remote_reservoir G H circle explored b k h R hk cap within large target time expand
  exact ⟨y,hy,F,sub,count,off,paths⟩

/-- Trim the second ball after deleting Q. Its original root is kept,
and the separation of the first reservoir from the circle ensures the
two retained sets are disjoint. -/
theorem second_reservoir {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H E Q circle F₁ : Finset V) (w : V) (k R : ℕ)
    (inside : E ⊆ H) (alive : w ∈ E \ Q) (onCircle : w ∈ circle) (pos : 0 < k)
    (far : Disjoint F₁ (regionBall G H circle R))
    (size : k ≤ (regionBall G (E \ Q) {w} R).card) :
    ∃ F₂ ⊆ E, F₂.card = k ∧ w ∈ F₂ ∧ Disjoint F₁ F₂ ∧ Disjoint F₂ Q ∧
      ∃ root : ↥F₂, root.val = w ∧
        ∀ v : ↥F₂, ∃ p : (G.induce (F₂ : Set V)).Walk root v, p.IsPath ∧ p.length ≤ R := by
  obtain ⟨F,sub,count,root,eq,paths⟩ := trim_rooted_ball G (E \ Q) w alive k R pos size
  have allowed := sub.trans (regionBall_subset G _ _ _)
  have inH := sub.trans (regionBall_mono_allowed G (Finset.sdiff_subset.trans inside) {w} R)
  refine ⟨F,allowed.trans Finset.sdiff_subset,count,eq ▸ root.property,?_,
    Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp (allowed hx)).2),root,eq,paths⟩
  apply far.mono_right
  intro x hx
  let v : ↥H := ⟨x,inside ((Finset.mem_sdiff.mp (allowed hx)).1)⟩
  obtain ⟨a,hw,p,hp⟩ := walk_to_regionBall G H {w} R v (inH hx)
  have start : a.val ∈ regionBall G H circle 0 :=
    Finset.mem_inter.mpr ⟨Finset.mem_singleton.mp hw ▸ onCircle,a.property⟩
  exact regionBall_mono G H circle (by simpa using hp : 0+p.length ≤ R)
    (regionBall_follow_walk G H circle p 0 start)

/-- Beyond a fixed girth threshold, the cubic seed absorbs both the
deleted circle and the part of the connector reachable in the current phase. -/
theorem eventual_phase_loss (b : ℕ) :
    ∃ g : ℕ, ∀ ℓ x N : ℕ, g ≤ ℓ → (ℓ+2)^3 ≤ x →
      (2/1000 : ℝ)/Real.sqrt (scale x)*x ≤ (N:ℝ)*b →
      2*(3*ℓ+2+1000*b*(Nat.log 2 x+1)*(Nat.log 2 x+3)) ≤ N := by
  let d := Real.log 2
  have hd : 0 < d := Real.log_pos (by norm_num)
  let A : ℝ := 3+8000*b/d^2
  let c : ℝ := d/(500*(b+1))
  obtain ⟨g,absorb⟩ := eventual_cycle_path_loss A c (by dsimp [A]; positivity) (by dsimp [c]; positivity)
  refine ⟨g,?_⟩
  intro ℓ x N big cubic expansion
  have pos : 0 < x := (by positivity : 0 < (ℓ+2)^3).trans_le cubic
  let L := Real.log (2*(x:ℝ))
  let j : ℝ := Nat.log 2 x
  have one := scale_one_le pos
  have scaleEq : scale x = L/d := rfl
  have Lpos : 0 < L := by rw [scaleEq] at one; have := (le_div_iff₀ hd).mp one; linarith
  have jlim : j ≤ scale x := (Real.natLog_le_logb x 2).trans
    (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast pos) (by linarith only [Nat.cast_nonneg (α := ℝ) x]))
  have prod : (j+1)*(j+3) ≤ (2*scale x)*(4*scale x) := by
    apply mul_le_mul _ _ (by dsimp [j]; positivity) (by linarith) <;> linarith
  have mult := mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ 1000*(b:ℝ))
  have expandA : 3*(ℓ:ℝ)+2 + 1000*b*(j+1)*(j+3) ≤ A*((ℓ:ℝ)+2+L^2) := by
    dsimp [A]
    rw [scaleEq] at mult
    have extra := mul_nonneg (by positivity : 0 ≤ 8000*(b:ℝ)/d^2) (by positivity : 0 ≤ (ℓ:ℝ)+2)
    ring_nf at mult extra ⊢
    nlinarith only [mult,extra,sq_nonneg L,Nat.cast_nonneg (α := ℝ) ℓ]
  have rootPos := Real.sqrt_pos.mpr ((by norm_num : (0:ℝ) < 1).trans_le one)
  have rootLe : Real.sqrt (scale x) ≤ scale x := by
    have rt : 1 ≤ Real.sqrt (scale x) := by simpa using Real.sqrt_le_sqrt one
    nlinarith [Real.sq_sqrt (show 0 ≤ scale x by linarith),mul_nonneg (sub_nonneg.mpr rt) (Real.sqrt_nonneg (scale x))]
  rw [div_mul_eq_mul_div,div_le_iff₀ rootPos] at expansion
  have upper : (N:ℝ)*b*Real.sqrt (scale x) ≤ N*(b+1)*scale x := by gcongr <;> linarith
  have expanded := expansion.trans upper
  rw [scaleEq] at expanded
  have cBound : c*x/(2*L) ≤ (N:ℝ)/2 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp [ne_of_gt (show 0 < (b:ℝ)+1 by positivity)]
    field_simp [hd.ne'] at expanded
    nlinarith only [expanded]
  have small := (expandA.trans_lt (absorb ℓ x big cubic)).le.trans cBound
  dsimp [j] at small
  exact_mod_cast (show 2*(3*(ℓ:ℝ)+2+1000*b*((Nat.log 2 x:ℝ)+1)*((Nat.log 2 x:ℝ)+3)) ≤ N by linarith only [small])

/-- Starting from a cubic ball at radius p, the circle and connector
losses do not prevent the ball reaching the prescribed dyadic target. -/
theorem reservoir_growth (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H X Z : Finset V) (ℓ p t h : ℕ), g ≤ ℓ → t+p ≤ 3*ℓ →
      (ℓ+2)^3 ≤ (regionBall G (H \ X) Z p).card →
      (∀ S ⊆ H, S.Nonempty → S.card < 2^h →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
      (∀ j, let B := regionBall G (H \ X) Z j
        ((outsideNeighbors G H B) ∩ X).card ≤ t+j+2) →
      2^h ≤ (regionBall G (H \ X) Z (p+1000*b*h*(h+2))).card := by
  obtain ⟨g,absorb⟩ := eventual_phase_loss b
  refine ⟨g,?_⟩
  intro V _ _ G _ H X Z ℓ p t h big init seed expand loss
  let Y := regionBall G (H \ X) Z p
  have non : Y.Nonempty := Finset.card_pos.mp ((by positivity : 0 < (ℓ+2)^3).trans_le seed)
  have sub := regionBall_subset G (H \ X) Z p
  rw [← restart_regionBall]
  apply radius_to_dyadic_target_with_time_bound G H X Y b h (by rwa [Finset.inter_eq_left.mpr sub]) expand
  intro j B below time
  have first : Y ⊆ B := by
    have base : regionBall G (H \ X) Y 0 = Y := Finset.inter_eq_left.mpr sub
    exact base.ge.trans (regionBall_mono G _ _ (Nat.zero_le j))
  have enough := absorb ℓ B.card (outsideNeighbors G H B).card big (seed.trans (Finset.card_le_card first))
    (expand B ((regionBall_subset G _ _ _).trans Finset.sdiff_subset) (non.mono first) below)
  have lost := loss (p+j)
  rw [← restart_regionBall] at lost
  change ((outsideNeighbors G H B) ∩ X).card ≤ t+(p+j)+2 at lost
  omega

/-- In the second reservoir the forbidden set consists of deleted circle
vertices Y and the shortest connector Q. Compute the loss in H itself. -/
theorem circle_connector_loss {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H Y : Finset V)
    {a z w : ↥(H \ Y)} (q : (G.induce ((H \ Y : Finset V) : Set V)).Walk a z)
    (least : ∀ p : (G.induce ((H \ Y : Finset V) : Set V)).Walk w z, q.length ≤ p.length) (j : ℕ) :
    let Q := q.support.toFinset.image Subtype.val
    let B := regionBall G (H \ (Y ∪ Q)) {w.val} j
    ((outsideNeighbors G H B) ∩ (Y ∪ Q)).card ≤ Y.card+j+2 := by
  classical
  intro Q B
  have eq : H \ (Y ∪ Q) = (H \ Y) \ Q := by ext; simp; tauto
  have path := connector_deletion_loss G (H \ Y) q least j
  change ((outsideNeighbors G (H \ Y) (regionBall G ((H \ Y) \ Q) {w.val} j)) ∩ Q).card ≤ j+2 at path
  rw [← eq] at path
  have cover : outsideNeighbors G H B ∩ (Y ∪ Q) ⊆ Y ∪ (outsideNeighbors G (H \ Y) B ∩ Q) := by
    intro x hx
    obtain ⟨out,forbidden⟩ := Finset.mem_inter.mp hx
    by_cases onY : x ∈ Y
    · exact Finset.mem_union_left _ onY
    obtain ⟨loc,adj⟩ := Finset.mem_filter.mp out
    obtain ⟨inH,offB⟩ := Finset.mem_sdiff.mp loc
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inH,onY⟩,offB⟩,adj⟩,(Finset.mem_union.mp forbidden).resolve_left onY⟩)
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  change ((outsideNeighbors G (H \ Y) B) ∩ Q).card ≤ j+2 at path
  omega

private theorem ball_survives_deletion {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D Q Z : Finset V) (p : ℕ) (off : Disjoint Q (regionBall G D Z p)) :
    regionBall G D Z p ⊆ regionBall G (D \ Q) Z p := by
  induction p with
  | zero =>
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hx).2,fun h => Finset.disjoint_left.mp off h hx⟩⟩
  | succ p ih =>
    have prev := ih (off.mono_right (regionBall_mono G D Z (Nat.le_succ p)))
    intro x hx
    rcases Finset.mem_union.mp hx with old|next
    · exact Finset.mem_union_left _ (prev old)
    by_cases used : x ∈ regionBall G (D \ Q) Z p
    · exact Finset.mem_union_left _ used
    obtain ⟨inside,y,hy,adj⟩ := Finset.mem_filter.mp next
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp inside).1,fun h => Finset.disjoint_left.mp off h hx⟩,used⟩,
      y,prev hy,adj⟩)

/-- The second root starts with its ball in H minus Y. Root separation
preserves that seed when Q is removed, and expansion takes it to 2^h. -/
theorem second_reservoir_ball_growth (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H Y : Finset V) {a z w : ↥(H \ Y)} (q : (G.induce ((H \ Y : Finset V) : Set V)).Walk a z)
      (ℓ p h : ℕ), g ≤ ℓ → Y.card+p ≤ 3*ℓ →
      (∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk w z, q.length ≤ path.length) →
      (∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk a w, 2*p < path.length) →
      (ℓ+2)^3 ≤ (regionBall G (H \ Y) {w.val} p).card →
      (∀ S ⊆ H, S.Nonempty → S.card < 2^h →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
      2^h ≤ (regionBall G ((H \ Y) \ q.support.toFinset.image Subtype.val) {w.val} (p+1000*b*h*(h+2))).card := by
  obtain ⟨g,grow⟩ := reservoir_growth b
  refine ⟨g,?_⟩
  intro V _ _ G _ H Y a z w q ℓ p h big init least far seed expand
  let Q := q.support.toFinset.image Subtype.val
  have off := connector_misses_starting_ball G (H \ Y) q least p far
  have kept := seed.trans (Finset.card_le_card (ball_survives_deletion G (H \ Y) Q {w.val} p off))
  have eq : H \ (Y ∪ Q) = (H \ Y) \ Q := by ext; simp; tauto
  rw [← eq] at kept
  have result := grow G H (Y ∪ Q) {w.val} ℓ p Y.card h big init kept expand
    (circle_connector_loss G H Y q least)
  rwa [eq] at result

/-- Grow from the first cubic seed, find a remote reservoir retaining
its center, and connect it by a shortest path from either circle root.
The exploration radius bounds the length of this actual connector. -/
theorem first_reservoir_connector (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H Y circle : Finset V) (u w : ↥(H \ Y)) (ℓ p h m R k : ℕ),
      g ≤ ℓ → Y.card+p ≤ 3*ℓ → 0 < k → k ≤ 2^h → 1000*b*h*(h+2) ≤ R →
      circle.card*(b+1)^(4*R) < 2^m → (∀ v, G.degree v ≤ b) →
      (ℓ+2)^3 ≤ (regionBall G (H \ Y) {u.val} p).card →
      (∀ S ⊆ H, S.Nonempty → S.card < 2^(max m h) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
      ∃ F ⊆ H, F.card = k ∧ Disjoint F (regionBall G H circle (3*R)) ∧
        (∀ x y : ↥F, ∃ path : (G.induce (F : Set V)).Walk x y, path.IsPath ∧ path.length ≤ 2*R) ∧
        ∃ a z : ↥(H \ Y), (a = u ∨ a = w) ∧ z.val ∈ F ∧
          ∃ q : (G.induce ((H \ Y : Finset V) : Set V)).Walk a z, q.IsPath ∧ q.length ≤ p+1000*b*m*(m+2) ∧
            ∀ a' : ↥(H \ Y), a' = u ∨ a' = w → ∀ z' : ↥(H \ Y), z'.val ∈ F →
              ∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk a' z', q.length ≤ path.length := by
  obtain ⟨g,grow⟩ := reservoir_growth b
  refine ⟨g,?_⟩
  intro V _ _ G _ H Y circle u w ℓ p h m R k big init pos target time pass cap seed expand
  let E := H \ Y
  let r := p+1000*b*m*(m+2)
  let explored := regionBall G E {u.val} r
  have amount : 2^m ≤ explored.card := by
    apply grow G H Y {u.val} ℓ p Y.card m big init seed
    · intro S sub hn small
      exact expand S sub hn (small.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left m h)))
    · intro j B
      exact (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
  obtain ⟨y,hy,F,sub,count,inF,far,diam⟩ := rooted_remote_reservoir G H circle explored b k h R pos cap
    ((regionBall_subset G E {u.val} r).trans Finset.sdiff_subset) (pass.trans_le amount) target time
    (fun S sub hn small => expand S sub hn (small.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right m h))))
  let v : ↥E := ⟨y,regionBall_subset G E _ r hy⟩
  obtain ⟨a,au,path,len⟩ := walk_to_regionBall G E {u.val} r v hy
  have eq : a = u := Subtype.ext (Finset.mem_singleton.mp au)
  subst a
  let roots : Set ↥E := {x | x = u ∨ x = w}
  let ends : Set ↥E := {x | x.val ∈ F}
  obtain ⟨a,ha,z,hz,q,hq,least,_⟩ := shortest_set_connector (G.induce (E : Set V)) roots ends
    ⟨u,Or.inl rfl,v,inF,⟨path⟩⟩
  exact ⟨F,sub.trans (regionBall_subset G H _ _),count,far,diam,a,z,ha,hz,q,hq,
    (least u (Or.inl rfl) v inF path).trans len,least⟩

/-- Complete the second reservoir and both routes for the orientation
chosen by the shortest connector. All radius and size assumptions concern
the starting ball, the expansion range, and the already constructed F₁. -/
theorem finish_reservoir_pair (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H Y circle F₁ : Finset V) (u w z : ↥(H \ Y)) (q : (G.induce ((H \ Y : Finset V) : Set V)).Walk u z)
      (ℓ p h R k : ℕ) (p₁ p₂ : G.Walk u.val w.val),
      g ≤ ℓ → Y.card+p ≤ 3*ℓ → 0 < k → k ≤ 2^h → p+1000*b*h*(h+2) ≤ R →
      u ≠ w → z.val ∈ F₁ → q.IsPath →
      (∀ a : ↥(H \ Y), a = u ∨ a = w → ∀ v : ↥(H \ Y), v.val ∈ F₁ →
        ∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk a v, q.length ≤ path.length) →
      (∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk u w, 2*p < path.length) →
      (ℓ+2)^3 ≤ (regionBall G (H \ Y) {w.val} p).card →
      (∀ S ⊆ H, S.Nonempty → S.card < 2^h →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
      Disjoint F₁ (regionBall G H circle R) → circle ⊆ H →
      (∀ x ∈ H \ Y, x ∈ circle → x = u.val ∨ x = w.val) →
      p₁.IsPath → p₂.IsPath → (∀ x ∈ p₁.support, x ∈ circle) → (∀ x ∈ p₂.support, x ∈ circle) →
      ∃ F₂ ⊆ H \ Y, F₂.card = k ∧ Disjoint F₁ F₂ ∧
        (∃ root : ↥F₂, root.val = w.val ∧ ∀ v : ↥F₂, ∃ path : (G.induce (F₂ : Set V)).Walk root v,
          path.IsPath ∧ path.length ≤ R) ∧
        ∃ a d : G.Walk z.val w.val, a.IsPath ∧ d.IsPath ∧
          a.length = q.length+p₁.length ∧ d.length = q.length+p₂.length ∧
          ∀ x, x ∈ a.support ∨ x ∈ d.support → (x ∈ F₁ ↔ x = z.val) ∧ (x ∈ F₂ ↔ x = w.val) := by
  obtain ⟨g,grow⟩ := second_reservoir_ball_growth b
  refine ⟨g,?_⟩
  intro V _ _ G _ H Y circle F₁ u w z q ℓ p h R k p₁ p₂ big init pos target time ne hz hq least far seed expand sep incl kept h₁ h₂ on₁ on₂
  let Q := q.support.toFinset.image Subtype.val
  have shortest := least w (Or.inr rfl) z hz
  have bound := grow G H Y q ℓ p h big init shortest far seed expand
  have size := target.trans (bound.trans (Finset.card_le_card (regionBall_mono G _ _ time)))
  have off := connector_misses_starting_ball G (H \ Y) q shortest p far
  have base : w.val ∈ regionBall G (H \ Y) {w.val} 0 := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,w.property⟩
  have alive : w.val ∈ (H \ Y) \ Q := Finset.mem_sdiff.mpr
    ⟨w.property,fun hx => Finset.disjoint_left.mp off hx (regionBall_mono G _ _ (Nat.zero_le p) base)⟩
  obtain ⟨F₂,sub,count,hw,dis,separate,root,eq,paths⟩ := second_reservoir G H (H \ Y) Q circle F₁ w.val k R
    Finset.sdiff_subset alive (on₁ _ p₁.end_mem_support) pos sep size
  have circleSub : circle ⊆ regionBall G H circle R := by
    have zero : regionBall G H circle 0 = circle := Finset.inter_eq_left.mpr incl
    exact zero.ge.trans (regionBall_mono G _ _ (Nat.zero_le R))
  exact ⟨F₂,sub,count,dis,⟨root,eq,paths⟩,attach_reservoir_routes (H \ Y) F₁ F₂ circle q hq hz hw ne least kept
    (sep.mono_right circleSub) sub separate p₁ p₂ h₁ h₂ on₁ on₂⟩

/-- The two disjoint reservoirs and their alternative simple routes.
The common added length is the length of the connector to the first root. -/
structure ReservoirPair {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (k R l₁ l₂ maxExtra : ℕ) where
  first : Finset V
  second : Finset V
  first_in : first ⊆ H
  second_in : second ⊆ H
  first_size : first.card = k
  second_size : second.card = k
  disjoint : Disjoint first second
  left : ↥first
  right : ↥second
  left_paths : ∀ x : ↥first, ∃ p : (G.induce (first : Set V)).Walk left x, p.IsPath ∧ p.length ≤ 2*R
  right_paths : ∀ x : ↥second, ∃ p : (G.induce (second : Set V)).Walk right x, p.IsPath ∧ p.length ≤ R
  route₁ : G.Walk left.val right.val
  route₂ : G.Walk left.val right.val
  simple₁ : route₁.IsPath
  simple₂ : route₂.IsPath
  extra : ℕ
  extra_le : extra ≤ maxExtra
  length₁ : route₁.length = extra+l₁
  length₂ : route₂.length = extra+l₂
  contact : ∀ x, x ∈ route₁.support ∨ x ∈ route₂.support →
    (x ∈ first ↔ x = left.val) ∧ (x ∈ second ↔ x = right.val)

/-- Part IV with both orientations: the two starting balls and the
inherited expansion produce a complete pair without prescribing which
root is nearest the remote reservoir. -/
theorem anchored_pair_of_seeds (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H Y circle : Finset V) (u w : ↥(H \ Y)) (ℓ p h m R k : ℕ) (p₁ p₂ : G.Walk u.val w.val),
      g ≤ ℓ → Y.card+p ≤ 3*ℓ → 0 < k → k ≤ 2^h → p+1000*b*h*(h+2) ≤ R →
      circle.card*(b+1)^(4*R) < 2^m → (∀ v, G.degree v ≤ b) →
      (∀ x ∈ ({u,w} : Finset ↥(H \ Y)), (ℓ+2)^3 ≤ (regionBall G (H \ Y) {x.val} p).card) →
      (∀ S ⊆ H, S.Nonempty → S.card < 2^(max m h) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
      u ≠ w → (∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk u w, 2*p < path.length) →
      circle ⊆ H → (∀ x ∈ H \ Y, x ∈ circle → x = u.val ∨ x = w.val) →
      p₁.IsPath → p₂.IsPath → (∀ x ∈ p₁.support, x ∈ circle) → (∀ x ∈ p₂.support, x ∈ circle) →
      ∃ B : ReservoirPair G H k R p₁.length p₂.length (p+1000*b*m*(m+2)), B.right.val ∈ circle := by
  obtain ⟨g₁,first⟩ := first_reservoir_connector b
  obtain ⟨g₂,finish⟩ := finish_reservoir_pair b
  refine ⟨max g₁ g₂,?_⟩
  intro V _ _ G _ H Y circle u w ℓ p h m R k p₁ p₂ big init pos target time pass cap seeds expand ne far incl kept hp₁ hp₂ on₁ on₂
  have gu := (le_max_left g₁ g₂).trans big
  have gw := (le_max_right g₁ g₂).trans big
  obtain ⟨F,sub,count,sep,diam,a,z,which,hz,q,hq,qlen,least⟩ := first G H Y circle u w ℓ p h m R k
    gu init pos target (by omega) pass cap (seeds u (by simp)) expand
  have sep' := sep.mono_right (regionBall_mono G H circle (show R ≤ 3*R by omega))
  have oriented : ∃ d : ↥(H \ Y), a ≠ d ∧ (d = u ∨ d = w) ∧
      (∀ x, (x = a ∨ x = d) ↔ (x = u ∨ x = w)) ∧
      (∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk a d, 2*p < path.length) ∧
      (∀ x ∈ H \ Y, x ∈ circle → x = a.val ∨ x = d.val) ∧
      ∃ l r : G.Walk a.val d.val, l.IsPath ∧ r.IsPath ∧
        (∀ x ∈ l.support, x ∈ circle) ∧ (∀ x ∈ r.support, x ∈ circle) ∧
        l.length = p₁.length ∧ r.length = p₂.length := by
    rcases which with rfl|rfl
    · exact ⟨w,ne,Or.inr rfl,fun _ => Iff.rfl,far,kept,p₁,p₂,hp₁,hp₂,on₁,on₂,rfl,rfl⟩
    · exact ⟨u,ne.symm,Or.inl rfl,fun _ => or_comm,fun path => by simpa using far path.reverse,
        fun x hx hc => (kept x hx hc).symm,p₁.reverse,p₂.reverse,hp₁.reverse,hp₂.reverse,
        fun x hx => on₁ x (by simpa using hx),fun x hx => on₂ x (by simpa using hx),
        Walk.length_reverse _,Walk.length_reverse _⟩
  obtain ⟨d,ad,du,roots,apart,remaining,l,r,hl,hr,ol,or',ll,lr⟩ := oriented
  have sd := seeds d (by rcases du with rfl|rfl <;> simp)
  obtain ⟨F₂,sub₂,count₂,dis,⟨root,eq,paths⟩,L,P,hL,hP,lenL,lenP,contacts⟩ :=
    finish G H Y circle F a d z q ℓ p h R k l r gw init pos target time ad hz hq
      (fun x hx => least x ((roots x).mp hx)) apart sd
      (fun S sub hn small => expand S sub hn (small.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right m h))))
      sep' incl remaining hl hr ol or'
  let left : ↥F := ⟨z.val,hz⟩
  refine ⟨⟨F,F₂,sub,sub₂.trans Finset.sdiff_subset,count,count₂,dis,left,root,diam left,paths,
    L.copy rfl eq.symm,P.copy rfl eq.symm,?_,?_,q.length,qlen,?_,?_,?_⟩,eq ▸ ol _ l.end_mem_support⟩
  · simpa using hL
  · simpa using hP
  · simpa [ll] using lenL
  · simpa [lr] using lenP
  · simpa [eq,left] using contacts

theorem reservoir_pair_of_seeds (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H Y circle : Finset V) (u w : ↥(H \ Y)) (ℓ p h m R k : ℕ) (p₁ p₂ : G.Walk u.val w.val),
      g ≤ ℓ → Y.card+p ≤ 3*ℓ → 0 < k → k ≤ 2^h → p+1000*b*h*(h+2) ≤ R →
      circle.card*(b+1)^(4*R) < 2^m → (∀ v, G.degree v ≤ b) →
      (∀ x ∈ ({u,w} : Finset ↥(H \ Y)), (ℓ+2)^3 ≤ (regionBall G (H \ Y) {x.val} p).card) →
      (∀ S ⊆ H, S.Nonempty → S.card < 2^(max m h) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
      u ≠ w → (∀ path : (G.induce ((H \ Y : Finset V) : Set V)).Walk u w, 2*p < path.length) →
      circle ⊆ H → (∀ x ∈ H \ Y, x ∈ circle → x = u.val ∨ x = w.val) →
      p₁.IsPath → p₂.IsPath → (∀ x ∈ p₁.support, x ∈ circle) → (∀ x ∈ p₂.support, x ∈ circle) →
      Nonempty (ReservoirPair G H k R p₁.length p₂.length (p+1000*b*m*(m+2))) := by
  obtain ⟨g,build⟩ := anchored_pair_of_seeds b
  refine ⟨g,?_⟩
  intro V _ _ G _ H Y circle u w ℓ p h m R k p₁ p₂ big init pos target time pass cap seeds expand ne far incl kept hp₁ hp₂ on₁ on₂
  obtain ⟨B,_⟩ := build G H Y circle u w ℓ p h m R k p₁ p₂ big init pos target time pass cap seeds expand ne far incl kept hp₁ hp₂ on₁ on₂
  exact ⟨B⟩

/-- Moving both ends to arbitrary reservoir contacts preserves the choice of
arc. The same two internal paths are used for both choices. -/
theorem ReservoirPair.atContacts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : Finset V} {k R l₁ l₂ M : ℕ} (B : ReservoirPair G H k R l₁ l₂ M)
    (a : ↥B.first) (b : ↥B.second) :
    ∃ t ≤ M + 3*R, ∃ p q : G.Walk a.val b.val,
      p.IsPath ∧ q.IsPath ∧ p.length = t+l₁ ∧ q.length = t+l₂ := by
  obtain ⟨i,hi,di⟩ := B.left_paths a
  obtain ⟨j,hj,dj⟩ := B.right_paths b
  let ei := SimpleGraph.Embedding.induce (G := G) (B.first : Set V)
  let ej := SimpleGraph.Embedding.induce (G := G) (B.second : Set V)
  let I := i.reverse.map ei.toHom
  let J := j.map ej.toHom
  have inside {F : Finset V} {x y : ↥F} (p : (G.induce (F : Set V)).Walk x y) :
      ∀ v ∈ (p.map (SimpleGraph.Embedding.induce (G := G) (F : Set V)).toHom).support, v ∈ F := by
    intro v hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨w,_,rfl⟩ := hv
    exact w.property
  have extend (p : G.Walk B.left.val B.right.val) (hp : p.IsPath)
      (hit : ∀ v ∈ p.support, v ∈ B.route₁.support ∨ v ∈ B.route₂.support) :
      ((I.append p).append J).IsPath := by
    apply HighEvenGirth.append_paths
    · apply HighEvenGirth.append_paths _ _ ((Walk.map_isPath_iff_of_injective ei.injective).mpr hi.reverse) hp
      exact fun v vi vp => ((B.contact v (hit v vp)).1).mp (inside i.reverse v vi)
    · exact (Walk.map_isPath_iff_of_injective ej.injective).mpr hj
    · intro v hv vj
      have vs := inside j v vj
      rcases (Walk.mem_support_append_iff ..).mp hv with vi|vp
      · exact False.elim (Finset.disjoint_left.mp B.disjoint (inside i.reverse v vi) vs)
      · exact ((B.contact v (hit v vp)).2).mp vs
  refine ⟨i.length + B.extra + j.length,by have := B.extra_le; omega,_,_,
    extend _ B.simple₁ (fun _ => Or.inl),extend _ B.simple₂ (fun _ => Or.inr),?_,?_⟩
  · simp [I,J,B.length₁,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · simp [I,J,B.length₂,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Erdos64.FixedOrdinaryGirth