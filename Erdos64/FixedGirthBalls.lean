import Erdos64.FixedGirthScales

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Breadth-first layers grown wholly within the allowed vertices. -/
noncomputable def regionBall (G : SimpleGraph V) [DecidableRel G.Adj]
    (allowed seeds : Finset V) : ℕ → Finset V
  | 0 => seeds ∩ allowed
  | r+1 => let B := regionBall G allowed seeds r
           B ∪ outsideNeighbors G allowed B

theorem regionBall_subset (G : SimpleGraph V) [DecidableRel G.Adj] (D Z : Finset V) (r : ℕ) :
    regionBall G D Z r ⊆ D := by
  induction r with
  | zero => exact Finset.inter_subset_right
  | succ r ih =>
    exact Finset.union_subset ih (fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)

theorem regionBall_mono (G : SimpleGraph V) [DecidableRel G.Adj] (D Z : Finset V) :
    Monotone (regionBall G D Z) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

/-- The radius controls an actual walk in the induced graph, including
when the seed set has several components. -/
theorem walk_to_regionBall (G : SimpleGraph V) [DecidableRel G.Adj] (D Z : Finset V)
    (r : ℕ) (v : ↥D) (hit : v.val ∈ regionBall G D Z r) :
    ∃ u : ↥D, u.val ∈ Z ∧ ∃ p : (G.induce (D : Set V)).Walk u v, p.length ≤ r := by
  induction r generalizing v with
  | zero => exact ⟨v,(Finset.mem_inter.mp hit).1,.nil,by simp⟩
  | succ r ih =>
    rcases Finset.mem_union.mp hit with old|next
    · obtain ⟨u,uz,p,short⟩ := ih v old
      exact ⟨u,uz,p,by omega⟩
    · obtain ⟨w,inB,edge⟩ := (Finset.mem_filter.mp next).2
      let a : ↥D := ⟨w,regionBall_subset G D Z r inB⟩
      obtain ⟨u,uz,p,short⟩ := ih a inB
      exact ⟨u,uz,p.concat edge,by simp; omega⟩

/-- Deleting X costs precisely the outside neighbors lying in X at each
step, even if most of the forbidden set is far from the current ball. -/
theorem growth_after_deletion (G : SimpleGraph V) [DecidableRel G.Adj] (H X Z : Finset V)
    (r : ℕ) :
    let B := regionBall G (H \ X) Z r
    (regionBall G (H \ X) Z (r+1)).card + ((outsideNeighbors G H B) ∩ X).card =
      B.card + (outsideNeighbors G H B).card := by
  classical
  intro B
  let N := outsideNeighbors G H B
  have remain : outsideNeighbors G (H \ X) B = N \ X := by
    ext v
    simp [N,outsideNeighbors]
    tauto
  have dis : Disjoint B (outsideNeighbors G (H \ X) B) :=
    Finset.disjoint_left.mpr (fun _ hv hn => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).2 hv)
  change (B ∪ outsideNeighbors G (H \ X) B).card + _ = _
  rw [Finset.card_union_of_disjoint dis,remain]
  have part := Finset.card_sdiff_add_card_inter N X
  change B.card + (N \ X).card + (N ∩ X).card = B.card + N.card
  rw [Nat.add_assoc,part]

/-- Over a phase in which each step gains at least a fixed fraction
1/d of the starting size, at most d steps suffice to double it. -/
theorem double_in_phase (f : ℕ → ℕ) (mono : Monotone f) (r u d : ℕ)
    (start : u ≤ f r) (gain : ∀ t, r ≤ t → t ≤ r+d → f t < 2*u → u ≤ d*(f (t+1)-f t)) :
    2*u ≤ f (r+d) := by
  by_contra! low
  have telescope (j : ℕ) (hj : j ≤ d) : j*u ≤ d*(f (r+j)-f r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have before := ih (by omega)
      have lt := (mono (show r+j ≤ r+d by omega)).trans_lt low
      have step := gain (r+j) (by omega) (by omega) lt
      have base := mono (show r ≤ r+j by omega)
      have next := mono (show r+j ≤ r+j+1 by omega)
      rw [Nat.succ_mul]
      calc
        _ ≤ d*(f (r+j)-f r) + d*(f (r+j+1)-f (r+j)) := Nat.add_le_add before step
        _ = _ := by
          rw [← Nat.mul_add]
          apply congrArg (d * ·)
          change _ = f (r+j+1) - f r
          omega
  by_cases dz : d = 0
  · subst d
    have := gain r le_rfl (by omega) (by simpa using low)
    simp at this
    omega
  · have bound := Nat.le_of_mul_le_mul_left (telescope d le_rfl) (Nat.pos_of_ne_zero dz)
    omega

private theorem sqrt_scale_dyadic {k j : ℕ} (pos : 0 < k) (cap : k < 2^(j+1)) :
    Real.sqrt (scale k) ≤ j+2 := by
  have pow : 2*k ≤ 2^(j+2) := by rw [pow_succ']; omega
  have scaleBound : scale k ≤ j+2 := calc
    _ ≤ Real.logb 2 ((2:ℝ)^(j+2)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast pow)
    _ = _ := by rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  have one := scale_one_le pos
  have root : 1 ≤ Real.sqrt (scale k) := by simpa using Real.sqrt_le_sqrt one
  have rest := mul_nonneg (sub_nonneg.mpr root) (Real.sqrt_nonneg (scale k))
  nlinarith [Real.sq_sqrt (show 0 ≤ scale k by linarith)]

/-- A dyadic target of 2^h is reached within 1000 b h(h+2) steps, provided
at most half the external neighbors of each intermediate ball are forbidden.
Only sizes up to the target require the small-set expansion estimate. -/
theorem radius_to_dyadic_target_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X Z : Finset V) (b h : ℕ) (start : (Z ∩ (H \ X)).Nonempty)
    (expand : ∀ r ≤ 1000*b*h*(h+2), let S := regionBall G (H \ X) Z r
      S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ) / Real.sqrt (scale S.card) * S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (forbidden : ∀ r, let B := regionBall G (H \ X) Z r
      B.card < 2^h → r ≤ 1000*b*(Nat.log 2 B.card+1)*(Nat.log 2 B.card+3) →
        2*((outsideNeighbors G H B) ∩ X).card ≤ (outsideNeighbors G H B).card) :
    2^h ≤ (regionBall G (H \ X) Z (1000*b*h*(h+2))).card := by
  classical
  let ball := regionBall G (H \ X) Z
  let f r := (ball r).card
  have mono : Monotone f := fun _ _ le => Finset.card_le_card (regionBall_mono G _ _ le)
  have base : 1 ≤ f 0 := Finset.card_pos.mpr start
  have phases (j : ℕ) (jh : j ≤ h) : 2^j ≤ f (1000*b*j*(j+2)) := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      let r := 1000*b*j*(j+2)
      let d := 1000*b*(j+2)
      have init : 2^j ≤ f r := ih (by omega)
      have step (t : ℕ) (rt : r ≤ t) (stop : t ≤ r+d) (short : f t < 2*2^j) :
          2^j ≤ d*(f (t+1)-f t) := by
        let B := ball t
        let N := outsideNeighbors G H B
        have lower := init.trans (mono rt)
        have pos : 0 < f t := (Nat.two_pow_pos j).trans_le lower
        have sc : B.card < 2^(j+1) := by simpa [pow_succ',B,f] using short
        have limit := sc.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) jh)
        have phase : j ≤ Nat.log 2 B.card := (Nat.le_log_iff_pow_le (by decide) pos.ne').2 lower
        have time : t ≤ 1000*b*(Nat.log 2 B.card+1)*(Nat.log 2 B.card+3) := by
          apply stop.trans
          dsimp [r,d]
          calc
            _ ≤ 1000*b*(j+1)*(j+3) := by nlinarith
            _ ≤ _ := by gcongr
        have endpoint : t ≤ 1000*b*h*(h+2) := by
          apply stop.trans
          dsimp [r,d]
          calc
            _ ≤ 1000*b*(j+1)*(j+3) := by nlinarith
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ jh) (by omega)
        have bound := expand t endpoint (Finset.card_pos.mp pos) limit
        have lost := forbidden t limit time
        have count := growth_after_deletion G H X Z t
        change f (t+1) + (N ∩ X).card = f t + N.card at count
        change 2*(N ∩ X).card ≤ N.card at lost
        have enough : N.card ≤ 2*(f (t+1)-f t) := by omega
        have root := sqrt_scale_dyadic pos sc
        have rp : 0 < Real.sqrt (scale (f t)) := Real.sqrt_pos.mpr
          (lt_of_lt_of_le (by norm_num) (scale_one_le pos))
        change (2/1000 : ℝ)/Real.sqrt (scale (f t))*f t ≤ (N.card : ℝ)*b at bound
        rw [div_mul_eq_mul_div,div_le_iff₀ rp] at bound
        have up : (N.card : ℝ)*b*Real.sqrt (scale (f t)) ≤
            2*((f (t+1)-f t : ℕ) : ℝ)*b*(j+2) := by
          gcongr
          exact_mod_cast enough
        have realBound : (f t : ℝ) ≤ (1000:ℝ)*b*(j+2)*((f (t+1)-f t : ℕ) : ℝ) := by
          linarith only [bound,up]
        exact lower.trans (by exact_mod_cast realBound)
      have doubled := double_in_phase f mono r (2^j) d init step
      rw [pow_succ']
      apply doubled.trans (mono ?_)
      dsimp [r,d]
      nlinarith
  exact phases h le_rfl

theorem radius_to_dyadic_target_with_time_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X Z : Finset V) (b h : ℕ) (start : (Z ∩ (H \ X)).Nonempty)
    (expand : ∀ S ⊆ H, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ) / Real.sqrt (scale S.card) * S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (forbidden : ∀ r, let B := regionBall G (H \ X) Z r
      B.card < 2^h → r ≤ 1000*b*(Nat.log 2 B.card+1)*(Nat.log 2 B.card+3) →
        2*((outsideNeighbors G H B) ∩ X).card ≤ (outsideNeighbors G H B).card) :
    2^h ≤ (regionBall G (H \ X) Z (1000*b*h*(h+2))).card :=
  radius_to_dyadic_target_local G H X Z b h start (fun r _ => expand _
    ((regionBall_subset G _ _ r).trans Finset.sdiff_subset)) forbidden

/-- A dyadic target of 2^h is reached within 1000 b h(h+2) steps, provided
at most half the external neighbors of each intermediate ball are forbidden.
Only sizes up to the target require the small-set expansion estimate. -/
theorem radius_to_dyadic_target (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X Z : Finset V) (b h : ℕ) (start : (Z ∩ (H \ X)).Nonempty)
    (expand : ∀ S ⊆ H, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ) / Real.sqrt (scale S.card) * S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (forbidden : ∀ r, let B := regionBall G (H \ X) Z r
      B.card < 2^h → 2*((outsideNeighbors G H B) ∩ X).card ≤ (outsideNeighbors G H B).card) :
    2^h ≤ (regionBall G (H \ X) Z (1000*b*h*(h+2))).card :=
  radius_to_dyadic_target_with_time_bound G H X Z b h start expand (fun r hr _ => forbidden r hr)

/-- Once two balls cover more vertices in total than the allowed set has,
they give a simple path between seeds inside the allowed induced graph. -/
theorem connect_region_balls (G : SimpleGraph V) [DecidableRel G.Adj] (D Z W : Finset V)
    (r t : ℕ) (cover : D.card < (regionBall G D Z r).card + (regionBall G D W t).card) :
    ∃ a b : ↥D, a.val ∈ Z ∧ b.val ∈ W ∧
      ∃ p : (G.induce (D : Set V)).Walk a b, p.IsPath ∧ p.length ≤ r+t := by
  classical
  let A := regionBall G D Z r
  let B := regionBall G D W t
  have joint : (A ∩ B).Nonempty := by
    have sub : A ∪ B ⊆ D := Finset.union_subset (regionBall_subset ..) (regionBall_subset ..)
    have count := Finset.card_union_add_card_inter A B
    have cap := Finset.card_le_card sub
    change D.card < A.card + B.card at cover
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := joint
  obtain ⟨xa,xb⟩ := Finset.mem_inter.mp hx
  let v : ↥D := ⟨x,regionBall_subset G D Z r xa⟩
  obtain ⟨a,az,p,hp⟩ := walk_to_regionBall G D Z r v xa
  obtain ⟨b,bw,q,hq⟩ := walk_to_regionBall G D W t v xb
  let path := p.append q.reverse
  exact ⟨a,b,az,bw,path.bypass,path.bypass_isPath,path.length_bypass_le.trans
    (by simpa [path] using Nat.add_le_add hp hq)⟩

/-- In the large-set regime each block of ceil(200 b log₂(2m)^2) layers
doubles the ball unless it already covers more than half the ambient H. -/
theorem majority_ball (G : SimpleGraph V) [DecidableRel G.Adj] (H X Z : Finset V) (b : ℕ)
    (start : (Z ∩ (H \ X)).Nonempty)
    (expand : ∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (forbidden : ∀ r, let B := regionBall G (H \ X) Z r
      2*B.card ≤ H.card → 2*((outsideNeighbors G H B) ∩ X).card ≤ (outsideNeighbors G H B).card) :
    let d := ⌈200*(b:ℝ)*(scale H.card)^2⌉₊
    ∀ h : ℕ, H.card < 2*2^h → H.card < 2*(regionBall G (H \ X) Z (h*d)).card := by
  classical
  intro d h past
  let ball := regionBall G (H \ X) Z
  let f r := (ball r).card
  have mono : Monotone f := fun _ _ le => Finset.card_le_card (regionBall_mono G _ _ le)
  have base : 0 < f 0 := Finset.card_pos.mpr start
  have non : H.Nonempty := start.mono (Finset.inter_subset_right.trans Finset.sdiff_subset)
  have scalePos := scale_one_le (Finset.card_pos.mpr non)
  have grow (t) (small : 2*f t ≤ H.card) : f t ≤ d*(f (t+1)-f t) := by
    let B := ball t
    let N := outsideNeighbors G H B
    have pos := base.trans_le (mono (Nat.zero_le t))
    have exp := expand B ((regionBall_subset G _ _ _).trans Finset.sdiff_subset) (Finset.card_pos.mp pos) small
    have count := growth_after_deletion G H X Z t
    have lost := forbidden t small
    change f (t+1) + (N ∩ X).card = f t + N.card at count
    change 2*(N ∩ X).card ≤ N.card at lost
    have enough : (N.card : ℝ) ≤ 2*((f (t+1)-f t : ℕ):ℝ) := by exact_mod_cast (show N.card ≤ 2*(f (t+1)-f t) by omega)
    change (1/100 : ℝ)/(scale H.card)^2*f t ≤ (N.card : ℝ)*b at exp
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (scale H.card)^2)] at exp
    have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg b)) (sq_nonneg (scale H.card))
    have ceil := Nat.le_ceil (200*(b:ℝ)*(scale H.card)^2)
    change _ ≤ (d : ℝ) at ceil
    have prod := mul_le_mul_of_nonneg_right ceil (Nat.cast_nonneg (f (t+1)-f t))
    exact_mod_cast (show (f t : ℝ) ≤ d*((f (t+1)-f t : ℕ):ℝ) by linarith only [exp,up,prod])
  by_contra! missed
  change 2*f (h*d) ≤ H.card at missed
  have inductionBound (j : ℕ) (jh : j ≤ h) : 2^j ≤ f (j*d) := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      have init := ih (by omega)
      rw [pow_succ',Nat.succ_mul j d]
      apply double_in_phase f mono _ _ _ init
      intro t start stop _
      have td : t ≤ h*d := stop.trans (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right d jh)
      exact (init.trans (mono start)).trans (grow t (by have := mono td; omega))
  have := inductionBound h le_rfl
  omega

/-- Trim just the last breadth-first layer. Every retained vertex has a
short path from the root entirely inside the retained induced graph. -/
theorem trim_rooted_ball (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (z : V) (hz : z ∈ D) (k r : ℕ) (pos : 0 < k)
    (size : k ≤ (regionBall G D {z} r).card) :
    ∃ T ⊆ regionBall G D {z} r, T.card = k ∧ ∃ root : ↥T, root.val = z ∧
      ∀ v : ↥T, ∃ p : (G.induce (T : Set V)).Walk root v, p.IsPath ∧ p.length ≤ r := by
  classical
  let B := regionBall G D {z}
  have base : B 0 = {z} := by simp [B,regionBall,hz]
  have root_mem (i) : z ∈ B i := (regionBall_mono G D {z} (Nat.zero_le i))
    (show z ∈ B 0 by simp [base])
  have reach (T : Finset V) (root : ↥T) (label : root.val = z) (i : ℕ) (sub : B i ⊆ T)
      (v : ↥T) (hv : v.val ∈ B i) : ∃ p : (G.induce (T : Set V)).Walk root v, p.length ≤ i := by
    induction i generalizing v with
    | zero =>
      have eq : root = v := Subtype.ext (label.trans (Finset.mem_singleton.mp (base ▸ hv)).symm)
      subst v
      exact ⟨.nil,by simp⟩
    | succ i ih =>
      have before : B i ⊆ T := (regionBall_mono G D {z} (Nat.le_succ i)).trans sub
      rcases Finset.mem_union.mp hv with old|next
      · obtain ⟨p,hp⟩ := ih before v old
        exact ⟨p,by omega⟩
      · obtain ⟨w,hw,edge⟩ := (Finset.mem_filter.mp next).2
        obtain ⟨p,hp⟩ := ih before ⟨w,before hw⟩ hw
        exact ⟨p.concat edge,by simp; omega⟩
  induction r with
  | zero =>
    have one : k = 1 := by change k ≤ (B 0).card at size; rw [base,Finset.card_singleton] at size; omega
    refine ⟨{z},by change _ ⊆ B 0; rw [base],by simp [one],⟨z,by simp⟩,rfl,?_⟩
    intro v
    have eq : v = ⟨z,by simp⟩ := Subtype.ext (Finset.mem_singleton.mp v.property)
    subst v
    exact ⟨.nil,by simp,by simp⟩
  | succ r ih =>
    by_cases small : k ≤ (B r).card
    · obtain ⟨T,hT,count,root,eq,paths⟩ := ih small
      refine ⟨T,hT.trans (regionBall_mono G D {z} (Nat.le_succ r)),count,root,eq,?_⟩
      intro v
      obtain ⟨p,hp,len⟩ := paths v
      exact ⟨p,hp,by omega⟩
    obtain ⟨T,old,inBall,count⟩ := Finset.exists_subsuperset_card_eq
      (regionBall_mono G D {z} (Nat.le_succ r)) (Nat.le_of_not_ge small) size
    let root : ↥T := ⟨z,old (root_mem r)⟩
    refine ⟨T,inBall,count,root,rfl,?_⟩
    intro v
    obtain ⟨p,hp⟩ : ∃ p : (G.induce (T : Set V)).Walk root v, p.length ≤ r+1 := by
      rcases Finset.mem_union.mp (inBall v.property) with prev|next
      · obtain ⟨p,len⟩ := reach T root rfl r old v prev
        exact ⟨p,by omega⟩
      · obtain ⟨w,hw,edge⟩ := (Finset.mem_filter.mp next).2
        obtain ⟨p,len⟩ := reach T root rfl r old ⟨w,old hw⟩ hw
        exact ⟨p.concat edge,by simp; omega⟩
    exact ⟨p.bypass,p.bypass_isPath,p.length_bypass_le.trans hp⟩

/-- Following a walk within D increases the required breadth-first
radius by at most its length. -/
theorem regionBall_follow_walk (G : SimpleGraph V) [DecidableRel G.Adj] (D Z : Finset V)
    {a b : ↥D} (p : (G.induce (D : Set V)).Walk a b) (r : ℕ)
    (start : a.val ∈ regionBall G D Z r) : b.val ∈ regionBall G D Z (r+p.length) := by
  induction p generalizing r with
  | nil => simpa using start
  | @cons a w b edge q ih =>
    have next : w.val ∈ regionBall G D Z (r+1) := by
      by_cases old : w.val ∈ regionBall G D Z r
      · exact Finset.mem_union_left _ old
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨w.property,old⟩,a.val,start,edge⟩)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (r+1) next

/-- A reservoir of radius r about a vertex outside the (s+r)-neighborhood
of the cycle misses the entire s-neighborhood, including after trimming. -/
theorem trim_rooted_ball_away_from_set (G : SimpleGraph V) [DecidableRel G.Adj] (D Z : Finset V)
    (y : ↥D) (s r k : ℕ) (far : y.val ∉ regionBall G D Z (s+r))
    (pos : 0 < k) (size : k ≤ (regionBall G D {y.val} r).card) :
    ∃ T ⊆ regionBall G D {y.val} r, T.card = k ∧ y.val ∈ T ∧ Disjoint T (regionBall G D Z s) ∧
      ∀ z : ↥T, ∀ v : ↥T, ∃ p : (G.induce (T : Set V)).Walk z v, p.IsPath ∧ p.length ≤ 2*r := by
  obtain ⟨T,sub,count,root,eq,paths⟩ := trim_rooted_ball G D y.val y.property k r pos size
  refine ⟨T,sub,count,eq ▸ root.property,Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx near
    let v : ↥D := ⟨x,regionBall_subset G D _ r (sub hx)⟩
    obtain ⟨u,uy,p,short⟩ := walk_to_regionBall G D {y.val} r v (sub hx)
    have eq : u = y := Subtype.ext (Finset.mem_singleton.mp uy)
    subst u
    have hit := regionBall_follow_walk G D Z p.reverse s near
    rw [Walk.length_reverse] at hit
    exact far (regionBall_mono G D Z (Nat.add_le_add_left short s) hit)
  · intro z v
    obtain ⟨a,_,ha⟩ := paths z
    obtain ⟨b,_,hb⟩ := paths v
    let p := a.reverse.append b
    exact ⟨p.bypass,p.bypass_isPath,p.length_bypass_le.trans (by dsimp [p]; simp; omega)⟩

theorem trim_ball_away_from_set (G : SimpleGraph V) [DecidableRel G.Adj] (D Z : Finset V)
    (y : ↥D) (s r k : ℕ) (far : y.val ∉ regionBall G D Z (s+r))
    (pos : 0 < k) (size : k ≤ (regionBall G D {y.val} r).card) :
    ∃ T ⊆ regionBall G D {y.val} r, T.card = k ∧ Disjoint T (regionBall G D Z s) ∧
      ∀ z : ↥T, ∀ v : ↥T, ∃ p : (G.induce (T : Set V)).Walk z v, p.IsPath ∧ p.length ≤ 2*r := by
  obtain ⟨T,sub,count,_,off,paths⟩ := trim_rooted_ball_away_from_set G D Z y s r k far pos size
  exact ⟨T,sub,count,off,paths⟩

/-- Choose a shortest path between the two sets. No internal vertex can
be in either set, since cutting there would shorten the connector. -/
theorem shortest_set_connector (G : SimpleGraph V) (S T : Set V)
    (joined : ∃ a ∈ S, ∃ b ∈ T, G.Reachable a b) :
    ∃ a ∈ S, ∃ b ∈ T, ∃ q : G.Walk a b, q.IsPath ∧
      (∀ u ∈ S, ∀ v ∈ T, ∀ p : G.Walk u v, q.length ≤ p.length) ∧
      ∀ i, 0 < i → i < q.length → q.getVert i ∉ S ∧ q.getVert i ∉ T := by
  classical
  let lengths (n : ℕ) := ∃ a ∈ S, ∃ b ∈ T, ∃ p : G.Walk a b, p.length = n
  obtain ⟨a,ha,b,hb,⟨walk⟩⟩ := joined
  have ex : ∃ n, lengths n := ⟨_,a,ha,b,hb,walk,rfl⟩
  obtain ⟨u,hu,v,hv,p,len⟩ := Nat.find_spec ex
  let q := p.bypass
  have least (a) (ha : a ∈ S) (b) (hb : b ∈ T) (w : G.Walk a b) : q.length ≤ w.length :=
    p.length_bypass_le.trans (len ▸ Nat.find_min' ex ⟨a,ha,b,hb,w,rfl⟩)
  refine ⟨u,hu,v,hv,q,p.bypass_isPath,least,?_⟩
  intro i pos hi
  constructor
  · intro h
    have lim := least _ h _ hv (q.drop i)
    rw [Walk.drop_length] at lim
    omega
  · intro h
    have lim := least _ hu _ h (q.take i)
    rw [Walk.take_length] at lim
    omega

/-- Appending the unused suffix of a shortest connector shows that a
walk from either starting root to its i-th vertex takes at least i steps. -/
theorem connector_index_le_length {G : SimpleGraph V} {a b w : V} (q : G.Walk a b)
    (least : ∀ p : G.Walk w b, q.length ≤ p.length) (i : ℕ) (hi : i ≤ q.length)
    (p : G.Walk w (q.getVert i)) : i ≤ p.length := by
  have lim := least (p.append (q.drop i))
  rw [Walk.length_append,Walk.drop_length] at lim
  omega

/-- In a ball of radius r about the other starting root, the connector
can occupy only its first r+1 vertices. At radius j+1 this bounds the
number of forbidden outside neighbors by j+2. -/
theorem connector_ball_overlap (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    {a b w : ↥D} (q : (G.induce (D : Set V)).Walk a b)
    (least : ∀ p : (G.induce (D : Set V)).Walk w b, q.length ≤ p.length) (r : ℕ) :
    ((q.support.toFinset.image Subtype.val) ∩ regionBall G D {w.val} r).card ≤ r+1 := by
  classical
  have cover : (q.support.toFinset.image Subtype.val) ∩ regionBall G D {w.val} r ⊆
      (Finset.range (r+1)).image (fun i => (q.getVert i).val) := by
    intro x hx
    obtain ⟨hit,ball⟩ := Finset.mem_inter.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨i,eq,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
    obtain ⟨u,uw,p,hp⟩ := walk_to_regionBall G D {w.val} r v ball
    have same : u = w := Subtype.ext (Finset.mem_singleton.mp uw)
    subst u
    subst v
    have lim := (connector_index_le_length q least i hi p).trans hp
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans (by simp))

/-- If the roots are more than 2r apart in D, no vertex of the
connector lies in the other root's starting ball of radius r. -/
theorem connector_misses_starting_ball (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    {a b w : ↥D} (q : (G.induce (D : Set V)).Walk a b)
    (least : ∀ p : (G.induce (D : Set V)).Walk w b, q.length ≤ p.length) (r : ℕ)
    (far : ∀ p : (G.induce (D : Set V)).Walk a w, 2*r < p.length) :
    Disjoint (q.support.toFinset.image Subtype.val) (regionBall G D {w.val} r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hit ball
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨i,eq,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
  obtain ⟨u,uw,p,hp⟩ := walk_to_regionBall G D {w.val} r v ball
  have same : u = w := Subtype.ext (Finset.mem_singleton.mp uw)
  subst u
  subst v
  have lim := connector_index_le_length q least i hi p
  have contradiction := far ((q.take i).append p.reverse)
  rw [Walk.length_append,Walk.length_reverse,Walk.take_length] at contradiction
  omega

theorem regionBall_mono_allowed (G : SimpleGraph V) [DecidableRel G.Adj]
    {D E : Finset V} (sub : D ⊆ E) (Z : Finset V) (r : ℕ) :
    regionBall G D Z r ⊆ regionBall G E Z r := by
  intro x hx
  let v : ↥D := ⟨x,regionBall_subset G D Z r hx⟩
  obtain ⟨u,uz,p,len⟩ := walk_to_regionBall G D Z r v hx
  let i : G.induce (D : Set V) ↪g G.induce (E : Set V) :=
    { toFun := fun y => ⟨y.val,sub y.property⟩
      inj' := fun _ _ eq => Subtype.ext (congrArg (fun y : ↥E => y.val) eq)
      map_rel_iff' := Iff.rfl }
  have start : (i u).val ∈ regionBall G E Z 0 := Finset.mem_inter.mpr ⟨uz,sub u.property⟩
  have reach := regionBall_follow_walk G E Z (p.map i.toHom) 0 start
  rw [Walk.length_map,zero_add] at reach
  exact regionBall_mono G E Z len reach

/-- For the actual ball grown with Q deleted, at most j+2 outside
neighbors in D are lost to Q at the j-th step. -/
theorem connector_deletion_loss (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    {a b w : ↥D} (q : (G.induce (D : Set V)).Walk a b)
    (least : ∀ p : (G.induce (D : Set V)).Walk w b, q.length ≤ p.length) (j : ℕ) :
    let Q := q.support.toFinset.image Subtype.val
    let B := regionBall G (D \ Q) {w.val} j
    ((outsideNeighbors G D B) ∩ Q).card ≤ j+2 := by
  classical
  intro Q B
  have sub : B ⊆ regionBall G D {w.val} j := regionBall_mono_allowed G Finset.sdiff_subset _ _
  have cover : outsideNeighbors G D B ∩ Q ⊆ Q ∩ regionBall G D {w.val} (j+1) := by
    intro x hx
    obtain ⟨out,onQ⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨onQ,?_⟩
    by_cases old : x ∈ regionBall G D {w.val} j
    · exact Finset.mem_union_left _ old
    obtain ⟨allowed,z,hz,adj⟩ := Finset.mem_filter.mp out
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp allowed).1,old⟩,z,sub hz,adj⟩)
  exact (Finset.card_le_card cover).trans (connector_ball_overlap G D q least (j+1))

end Erdos64.FixedOrdinaryGirth
