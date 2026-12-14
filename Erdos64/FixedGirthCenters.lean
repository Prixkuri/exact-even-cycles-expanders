import Erdos64.FixedGirthConnectors

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Section V, center selection. The separation is measured in the
original induced graph on H. The set W can reserve earlier work before
the first center is selected. -/
theorem separated_center_reservoirs (G : SimpleGraph V) [DecidableRel G.Adj]
    (H W : Finset V) (b k h R gap n : ℕ) (hk : 0 < k)
    (cap : ∀ x, G.degree x ≤ b) (target : k ≤ 2^h) (time : 1000*b*h*(h+2) ≤ R)
    (expand : ∀ A ⊆ H, A.Nonempty → A.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale A.card)*A.card ≤ ((outsideNeighbors G H A).card : ℝ)*b)
    (room : ∀ j < n, (W.card+j*k)*(b+1)^(gap+R) < H.card) :
    ∃ C : Finset (Finset V), C.card = n ∧
      (∀ F ∈ C, F ⊆ H ∧ F.card = k ∧ Disjoint F (regionBall G H W gap) ∧
        ∀ u v : ↥F, ∃ p : (G.induce (F : Set V)).Walk u v, p.IsPath ∧ p.length ≤ 2*R) ∧
      ∀ F ∈ C, ∀ E ∈ C, F ≠ E → ∀ u v : ↥H, u.val ∈ F → v.val ∈ E →
        ∀ p : (G.induce (H : Set V)).Walk u v, gap < p.length := by
  classical
  induction n with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨C,card,good,apart⟩ := ih (fun j hj => room j (by omega))
    let U := W ∪ C.biUnion id
    have count : U.card ≤ W.card+n*k := by
      have sum : (∑ E ∈ C, E.card) = n*k := by
        calc _ = ∑ _E ∈ C, k := Finset.sum_congr rfl (fun E he => (good E he).2.1)
             _ = _ := by simp [card]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le.trans (le_of_eq sum)) _)
    have limit := (regionBall_card_upper G H U b cap (gap+R)).trans
      (Nat.mul_le_mul_right _ count)
    obtain ⟨y,hy,far⟩ := Finset.exists_mem_notMem_of_card_lt_card (limit.trans_lt (room n (by omega)))
    have start : (({y} : Finset V) ∩ (H \ ∅)).Nonempty := ⟨y,by simp [hy]⟩
    have grow := radius_to_dyadic_target G H ∅ {y} b h start expand (by simp)
    simp only [Finset.sdiff_empty] at grow
    obtain ⟨F,sub,size,off,paths⟩ := trim_ball_away_from_set G H U ⟨y,hy⟩ gap R k far hk
      (target.trans (grow.trans (Finset.card_le_card (regionBall_mono G H {y} time))))
    have within := sub.trans (regionBall_subset G H {y} R)
    have separate (E) (he : E ∈ C) (u v : ↥H) (hu : u.val ∈ E) (hv : v.val ∈ F)
        (p : (G.induce (H : Set V)).Walk u v) : gap < p.length := by
      by_contra! short
      have seed : u.val ∈ regionBall G H U 0 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E,he,hu⟩),u.property⟩
      have reached := regionBall_follow_walk G H U p 0 seed
      exact Finset.disjoint_left.mp off hv (regionBall_mono G H U short (by simpa using reached))
    have fresh : F ∉ C := by
      intro old
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (size.symm ▸ hk)
      have bad := separate F old ⟨x,within hx⟩ ⟨x,within hx⟩ hx hx .nil
      simp at bad
    refine ⟨insert F C,by simp [fresh,card],?_,?_⟩
    · intro E he
      rcases Finset.mem_insert.mp he with rfl|old
      · refine ⟨within,size,Finset.disjoint_left.mpr ?_,paths⟩
        intro x hx near
        let v : ↥H := ⟨x,within hx⟩
        obtain ⟨u,hw,p,short⟩ := walk_to_regionBall G H W gap v near
        have seed : u.val ∈ regionBall G H U 0 :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hw,u.property⟩
        have reached := regionBall_follow_walk G H U p 0 seed
        exact Finset.disjoint_left.mp off hx (regionBall_mono G H U short (by simpa using reached))
      · exact good E old
    · intro E he D hd ne u v hu hv p
      rcases Finset.mem_insert.mp he with rfl|oe
      · have old := (Finset.mem_insert.mp hd).resolve_left ne.symm
        simpa using separate D old v u hv hu p.reverse
      · rcases Finset.mem_insert.mp hd with rfl|od
        · exact separate E oe u v hu hv p
        · exact apart E oe D od ne u v hu hv p

/-- A connection from one or more centers can treat every center on the
protected list as a single forbidden set. Deleting arbitrary used
vertices does not invalidate the separation. -/
theorem center_families_remote (G : SimpleGraph V) [DecidableRel G.Adj]
    (H Z : Finset V) (C A B : Finset (Finset V)) (r gap : ℕ) (radius : r ≤ gap)
    (left : A ⊆ C) (right : B ⊆ C) (dis : Disjoint A B)
    (apart : ∀ F ∈ C, ∀ E ∈ C, F ≠ E → ∀ u v : ↥H, u.val ∈ F → v.val ∈ E →
      ∀ p : (G.induce (H : Set V)).Walk u v, gap < p.length) :
    Disjoint (regionBall G (H \ Z) (A.biUnion id) r) (B.biUnion id) := by
  apply Finset.disjoint_left.mpr
  intro x near hit
  have nearH := regionBall_mono_allowed G Finset.sdiff_subset (A.biUnion id) r near
  let v : ↥H := ⟨x,regionBall_subset G H _ r nearH⟩
  obtain ⟨u,hu,p,short⟩ := walk_to_regionBall G H _ r v nearH
  obtain ⟨F,hf,uf⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨E,he,ve⟩ := Finset.mem_biUnion.mp hit
  have ne : F ≠ E := fun eq => Finset.disjoint_left.mp dis hf (eq ▸ he)
  exact (not_lt_of_ge (short.trans radius)) (apart F (left hf) E (right he) ne u v uf ve p)

omit [Fintype V] in
/-- Counting entire protected reservoirs uses only their number and
common size, irrespective of which parts of the small deletion set
already lie inside them. -/
theorem protected_center_cost {Z : Finset V} {B : Finset (Finset V)} {k n : ℕ}
    (count : B.card ≤ n) (sizes : ∀ F ∈ B, F.card ≤ k) :
    (Z ∪ B.biUnion id).card ≤ Z.card+n*k := by
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ F ∈ B, F.card := Finset.card_biUnion_le
    _ ≤ ∑ _F ∈ B, k := Finset.sum_le_sum sizes
    _ = B.card*k := by simp
    _ ≤ n*k := Nat.mul_le_mul_right k count

/-- Any polynomial initial exclusion and a fixed number of rounded
polynomial-size centers fit even after taking a quadratic-logarithmic
neighborhood. The threshold is uniform in the integer radius. -/
theorem eventual_center_room (b n d : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ w r : ℕ,
      (w : ℝ) ≤ (scale m)^d →
      (r : ℝ) ≤ A*(1+Real.logb 2 (scale m))^2 →
      (w+n*⌈(scale m)^d⌉₊)*(b+1)^r < m := by
  let c := d*Real.log 2 + 4*A*Real.log ((b:ℝ)+1) + 1
  have lb : 0 ≤ Real.log ((b:ℝ)+1) := Real.log_nonneg (by linarith [show (0:ℝ) ≤ b by positivity])
  have ld : 0 ≤ (d:ℝ)*Real.log 2 := by positivity
  have cp : 0 < c := by dsimp [c]; positivity
  obtain ⟨m₀,lim⟩ := Filter.eventually_atTop.1 (eventual_deletion_budget c
    (2*(1+2*(n:ℝ))) cp (by positivity))
  have scaleGrow : Filter.Tendsto (fun m : ℕ => scale m) Filter.atTop Filter.atTop := by
    apply (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  obtain ⟨m₁,above⟩ := Filter.eventually_atTop.1 (scaleGrow.eventually_ge_atTop 2)
  refine ⟨max m₀ m₁,?_⟩
  intro m big w r hw hr
  let s := scale m
  let L := Real.logb 2 s
  have hs : 2 ≤ s := above _ ((le_max_right ..).trans big)
  have hL : 1 ≤ L := by
    simpa [L] using Real.logb_le_logb_of_le (b := (2:ℝ)) (by norm_num) (by norm_num : (0:ℝ)<2) hs
  have L₈ : L ≤ L^8 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 8 by decide)
  have L₂ : L^2 ≤ L^8 := pow_le_pow_right₀ hL (by decide)
  have hlog : Real.log s = Real.log 2 * L := by
    dsimp [L,Real.logb]; field_simp
  have radius : (r:ℝ) ≤ 4*A*L^8 := by
    change _ ≤ A*(1+L)^2 at hr
    have sq := mul_self_le_mul_self (by linarith : 0 ≤ 1+L) (by linarith : 1+L ≤ 2*L)
    nlinarith only [hr,mul_le_mul_of_nonneg_left sq hA.le,mul_le_mul_of_nonneg_left L₂ hA.le]
  have expo : (d:ℝ)*Real.log s + r*Real.log ((b:ℝ)+1) ≤ c*L^8 := by
    rw [hlog]
    dsimp [c]
    nlinarith only [mul_le_mul_of_nonneg_left L₈ ld,mul_le_mul_of_nonneg_right radius lb,
      pow_nonneg (by linarith : 0 ≤ L) 8]
  have product : s^d*((b:ℝ)+1)^r ≤ Real.exp (c*L^8) := by
    have h := Real.exp_le_exp.mpr expo
    rwa [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by linarith : 0 < s),
      Real.exp_log (by positivity : 0 < (b:ℝ)+1)] at h
  have powerOne : 1 ≤ s^d := one_le_pow₀ (by linarith)
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ s^d by positivity)
  have pref : (w:ℝ)+n*⌈s^d⌉₊ ≤ (1+2*(n:ℝ))*s^d := by
    change (w:ℝ) ≤ s^d at hw
    nlinarith only [hw,mul_le_mul_of_nonneg_left (by linarith : (⌈s^d⌉₊:ℝ) ≤ 2*s^d) (Nat.cast_nonneg n)]
  have bound := (mul_le_mul_of_nonneg_right pref (show 0 ≤ ((b:ℝ)+1)^r by positivity)).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left product (show 0 ≤ 1+2*(n:ℝ) by positivity))
  have last := lim m ((le_max_left ..).trans big)
  change 2*(1+2*(n:ℝ))*Real.exp (c*L^8) ≤ m at last
  exact_mod_cast (show ((w:ℝ)+n*⌈s^d⌉₊)*((b:ℝ)+1)^r < m by
    nlinarith only [bound,last,mul_pos (show 0 < 1+2*(n:ℝ) by positivity) (Real.exp_pos (c*L^8))])

/-- The center family in Section V with D = ceil(s^40). No separate
room hypothesis is needed once the ambient order is large. -/
theorem polynomial_center_family (b n : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ m₀ : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (H W : Finset V)
      (h R gap : ℕ), m₀ ≤ H.card → H.Nonempty → (∀ x, G.degree x ≤ b) →
      (W.card : ℝ) ≤ (scale H.card)^40 →
      ((gap+R : ℕ) : ℝ) ≤ A*(1+Real.logb 2 (scale H.card))^2 →
      ⌈(scale H.card)^40⌉₊ ≤ 2^h → 1000*b*h*(h+2) ≤ R →
      (∀ U ⊆ H, U.Nonempty → U.card < 2^h →
        (2/1000 : ℝ)/Real.sqrt (scale U.card)*U.card ≤ ((outsideNeighbors G H U).card : ℝ)*b) →
      ∃ C : Finset (Finset V), C.card = n ∧
        (∀ F ∈ C, F ⊆ H ∧ F.card = ⌈(scale H.card)^40⌉₊ ∧ Disjoint F (regionBall G H W gap) ∧
          ∀ u v : ↥F, ∃ p : (G.induce (F : Set V)).Walk u v, p.IsPath ∧ p.length ≤ 2*R) ∧
        ∀ F ∈ C, ∀ E ∈ C, F ≠ E → ∀ u v : ↥H, u.val ∈ F → v.val ∈ E →
          ∀ p : (G.induce (H : Set V)).Walk u v, gap < p.length := by
  obtain ⟨m₀,budget⟩ := eventual_center_room b n 40 A hA
  refine ⟨m₀,?_⟩
  intro G _ H W h R gap big inhabited cap cost radius target time expand
  have s := scale_one_le (Finset.card_pos.mpr inhabited)
  have hk : 0 < ⌈(scale H.card)^40⌉₊ := Nat.ceil_pos.mpr (pow_pos (by linarith) 40)
  apply separated_center_reservoirs G H W b _ h R gap n hk cap target time expand
  intro j hj
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ hj.le) _)) (budget _ big _ _ cost radius)

end Erdos64.FixedOrdinaryGirth
