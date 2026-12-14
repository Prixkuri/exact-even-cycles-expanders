import Erdos64.FixedGirthReservoirs

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Section V, second growth phase. Once expansion of the starting ball
pays twice the full deletion budget, the same budget works at every
subsequent radius until the ball contains a majority of the original H. -/
theorem majority_after_threshold (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X S : Finset V) (b r h : ℕ) (hb : 0 < b)
    (non : (regionBall G (H \ X) S r).Nonempty)
    (budget : (2 : ℝ)*X.card*b ≤
      (1/100 : ℝ)/(scale H.card)^2*(regionBall G (H \ X) S r).card)
    (expand : ∀ A ⊆ H, A.Nonempty → 2*A.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*A.card ≤ ((outsideNeighbors G H A).card : ℝ)*b)
    (depth : H.card < 2*2^h) :
    H.card < 2*(regionBall G (H \ X) S (r+h*⌈200*(b:ℝ)*(scale H.card)^2⌉₊)).card := by
  let D := H \ X
  let A := regionBall G D S r
  have sub : A ⊆ D := regionBall_subset .. 
  have initial : (A ∩ D).Nonempty := by rwa [Finset.inter_eq_left.mpr sub]
  have loss (t : ℕ) : let B := regionBall G D A t
      2*B.card ≤ H.card → 2*((outsideNeighbors G H B) ∩ X).card ≤ (outsideNeighbors G H B).card := by
    intro B small
    have grows : A ⊆ B := by
      have step := regionBall_mono G D A (Nat.zero_le t)
      simpa [regionBall,Finset.inter_eq_left.mpr sub] using step
    have bound := expand B ((regionBall_subset G D A t).trans Finset.sdiff_subset) (non.mono grows) small
    have inc : (A.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card grows
    have coeff : 0 ≤ (1/100 : ℝ)/(scale H.card)^2 := by positivity
    have cap := budget.trans ((mul_le_mul_of_nonneg_left inc coeff).trans bound)
    have size : 2*X.card ≤ (outsideNeighbors G H B).card := by
      exact_mod_cast (le_of_mul_le_mul_right cap (by exact_mod_cast hb : (0 : ℝ) < b))
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_right)).trans size
  have result := majority_ball G H X A b initial expand loss h depth
  simpa only [A,D,restart_regionBall] using result

/-- A bounded simple connector in the surviving induced graph. Its
interior avoids both entire candidate sets, even for multiple candidates
on either side. -/
theorem connector_after_threshold (G : SimpleGraph V) [DecidableRel G.Adj]
    (H X S T : Finset V) (b r h : ℕ) (hb : 0 < b)
    (ready : ∀ A ∈ ([S,T] : List (Finset V)), (regionBall G (H \ X) A r).Nonempty ∧
      (2 : ℝ)*X.card*b ≤ (1/100 : ℝ)/(scale H.card)^2*(regionBall G (H \ X) A r).card)
    (expand : ∀ A ⊆ H, A.Nonempty → 2*A.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*A.card ≤ ((outsideNeighbors G H A).card : ℝ)*b)
    (depth : H.card < 2*2^h) :
    ∃ a b' : ↥(H \ X), a.val ∈ S ∧ b'.val ∈ T ∧
      ∃ p : (G.induce ((H \ X : Finset V) : Set V)).Walk a b', p.IsPath ∧
        p.length ≤ 2*(r+h*⌈200*(b:ℝ)*(scale H.card)^2⌉₊) ∧
        ∀ i, 0 < i → i < p.length → (p.getVert i).val ∉ S ∧ (p.getVert i).val ∉ T := by
  let D := H \ X
  let n := r+h*⌈200*(b:ℝ)*(scale H.card)^2⌉₊
  have maj (A) (mem : A ∈ ([S,T] : List (Finset V))) : H.card < 2*(regionBall G D A n).card :=
    majority_after_threshold G H X A b r h hb (ready A mem).1 (ready A mem).2 expand depth
  have hs := maj S (by simp)
  have ht := maj T (by simp)
  have cap : D.card ≤ H.card := Finset.card_le_card Finset.sdiff_subset
  obtain ⟨a,c,ha,hc,p,_,len⟩ := connect_region_balls G D S T n n (by omega)
  obtain ⟨u,hu,v,hv,q,path,least,inside⟩ := shortest_set_connector (G.induce (D : Set V))
    {x | x.val ∈ S} {x | x.val ∈ T} ⟨a,ha,c,hc,⟨p⟩⟩
  exact ⟨u,v,hu,hv,q,path,(least a ha c hc p).trans (by simpa [two_mul] using len),inside⟩

/-- Deleting protected reservoirs outside the entire first-phase ball
leaves every layer up to the prescribed radius unchanged. -/
theorem regionBall_delete_remote (G : SimpleGraph V) [DecidableRel G.Adj]
    (D S Y : Finset V) (n : ℕ) (far : Disjoint (regionBall G D S n) Y) :
    regionBall G (D \ Y) S n = regionBall G D S n := by
  apply Finset.Subset.antisymm (regionBall_mono_allowed G Finset.sdiff_subset S n)
  induction n with
  | zero =>
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,Finset.disjoint_left.mp far hx⟩⟩
  | succ n ih =>
    have prev := ih (far.mono_left (regionBall_mono G D S (Nat.le_succ n)))
    intro x hx
    have safe := Finset.disjoint_left.mp far hx
    rcases Finset.mem_union.mp hx with old|next
    · exact Finset.mem_union_left _ (prev old)
    · by_cases used : x ∈ regionBall G (D \ Y) S n
      · exact Finset.mem_union_left _ used
      · obtain ⟨xd,v,hv,edge⟩ := Finset.mem_filter.mp next
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp xd).1,safe⟩,used⟩,
          v,prev hv,edge⟩)

/-- The first growth phase charges only the small deleted set Z. A remote
set Y can have arbitrary size during this phase. -/
theorem dyadic_growth_away_from_reservoirs (G : SimpleGraph V) [DecidableRel G.Adj]
    (H Z Y S : Finset V) (b h : ℕ) (hb : 0 < b)
    (start : (S ∩ (H \ Z)).Nonempty)
    (far : Disjoint (regionBall G (H \ Z) S (1000*b*h*(h+2))) Y)
    (expand : ∀ A ⊆ H, A.Nonempty → A.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale A.card)*A.card ≤ ((outsideNeighbors G H A).card : ℝ)*b)
    (budget : ∀ m : ℕ, (S ∩ (H \ Z)).card ≤ m → m ≤ H.card → m < 2^h →
      (2 : ℝ)*Z.card*b ≤ (2/1000 : ℝ)/Real.sqrt (scale m)*m) :
    2^h ≤ (regionBall G (H \ (Z ∪ Y)) S (1000*b*h*(h+2))).card := by
  have same : H \ (Z ∪ Y) = (H \ Z) \ Y := by ext; simp [and_assoc]
  rw [same,regionBall_delete_remote G _ _ _ _ far]
  have base (r) : S ∩ (H \ Z) ⊆ regionBall G (H \ Z) S r :=
    regionBall_mono G _ _ (Nat.zero_le r)
  apply radius_to_dyadic_target_local G H Z S b h start
  · intro r _ A non small
    exact expand A ((regionBall_subset G _ _ _).trans Finset.sdiff_subset) non small
  · intro r A small _
    have sub := base r
    have bound := expand A ((regionBall_subset G _ _ _).trans Finset.sdiff_subset) (start.mono sub) small
    have cap := (budget A.card (Finset.card_le_card sub) (Finset.card_le_card ((regionBall_subset G _ _ _).trans Finset.sdiff_subset)) small).trans bound
    have size : 2*Z.card ≤ (outsideNeighbors G H A).card := by
      exact_mod_cast (le_of_mul_le_mul_right cap (by exact_mod_cast hb : (0 : ℝ) < b))
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.inter_subset_right)).trans size

/-- Section V with the paper's polynomial budgets. Each candidate side
contains a reservoir of size at least s^40. The joint deleted set costs
at most K s^40, while only K s^12 deleted vertices are charged before
reaching the dyadic target at least s^44. -/
theorem polynomial_reservoir_connector (G : SimpleGraph V) [DecidableRel G.Adj]
    (H Z Y S T : Finset V) (b k h : ℕ) (K : ℝ) (hb : 0 < b) (hK : 1 ≤ K)
    (order : H.Nonempty) (large : 2000*K*b ≤ scale H.card)
    (smallCost : (Z.card : ℝ) ≤ K*(scale H.card)^12)
    (totalCost : ((Z ∪ Y).card : ℝ) ≤ K*(scale H.card)^40)
    (target : (scale H.card)^44 ≤ (2:ℝ)^k)
    (candidates : ∀ A ∈ ([S,T] : List (Finset V)), A ⊆ H ∧
      (scale H.card)^40 ≤ A.card ∧ Disjoint (regionBall G (H \ Z) A (1000*b*k*(k+2))) Y)
    (localExp : ∀ A ⊆ H, A.Nonempty → A.card < 2^k →
      (2/1000 : ℝ)/Real.sqrt (scale A.card)*A.card ≤ ((outsideNeighbors G H A).card : ℝ)*b)
    (globalExp : ∀ A ⊆ H, A.Nonempty → 2*A.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*A.card ≤ ((outsideNeighbors G H A).card : ℝ)*b)
    (depth : H.card < 2*2^h) :
    ∃ a c : ↥(H \ (Z ∪ Y)), a.val ∈ S ∧ c.val ∈ T ∧
      ∃ p : (G.induce ((H \ (Z ∪ Y) : Finset V) : Set V)).Walk a c, p.IsPath ∧
        p.length ≤ 2*(1000*b*k*(k+2)+h*⌈200*(b:ℝ)*(scale H.card)^2⌉₊) ∧
        ∀ i, 0 < i → i < p.length → (p.getVert i).val ∉ S ∧ (p.getVert i).val ∉ T := by
  let s := scale H.card
  have one : 1 ≤ s := scale_one_le (Finset.card_pos.mpr order)
  have pos : 0 < s := by linarith
  have bOne : (1:ℝ) ≤ b := by exact_mod_cast hb
  have Kn : 0 ≤ K := by linarith
  have Ksmall : K ≤ s := by nlinarith [mul_le_mul_of_nonneg_left bOne (show 0 ≤ K by linarith)]
  have powLe {i j : ℕ} (ij : i ≤ j) : s^i ≤ s^j := pow_le_pow_right₀ one ij
  have zBound : (Z.card : ℝ) ≤ s^13 := smallCost.trans (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right Ksmall (pow_nonneg pos.le 12)])
  apply connector_after_threshold G H (Z ∪ Y) S T b _ h hb _ globalExp depth
  intro A mem
  obtain ⟨sub,size,far⟩ := candidates A mem
  have cover : A ⊆ (A ∩ (H \ Z)) ∪ Z := by
    intro x hx
    by_cases hz : x ∈ Z
    · exact Finset.mem_union_right _ hz
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_sdiff.mpr ⟨sub hx,hz⟩⟩)
  have cnt := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have count : s^40 ≤ ((A ∩ (H \ Z)).card : ℝ) + Z.card :=
    size.trans (by exact_mod_cast cnt)
  have two : 2 ≤ s := by nlinarith [mul_le_mul_of_nonneg_left bOne (show 0 ≤ K by linarith)]
  have enough : 2*s^14 ≤ s^40 := by
    calc 2*s^14 ≤ s^15 := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right two (pow_nonneg pos.le 14)]
         _ ≤ _ := powLe (by decide)
  have seed : s^14 ≤ ((A ∩ (H \ Z)).card : ℝ) := by linarith [powLe (show 13 ≤ 14 by decide)]
  have non : (A ∩ (H \ Z)).Nonempty := Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (pow_pos pos 14) seed))
  have grow := dyadic_growth_away_from_reservoirs G H Z Y A b k hb non far localExp (by
    intro m start cap _
    have mpos := (Finset.card_pos.mpr non).trans_le start
    have sm := scale_one_le mpos
    have logLe : scale m ≤ s := by
      have hpos := Finset.card_pos.mpr order
      unfold s scale
      apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mpr
      exact_mod_cast Nat.mul_le_mul_left 2 cap
    have root : Real.sqrt (scale m) ≤ s := by
      by_contra! bad
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ scale m),mul_pos (sub_pos.mpr bad) (by linarith : 0 < Real.sqrt (scale m)+s),mul_nonneg (sub_nonneg.mpr one) pos.le]
    have lower : s^14 ≤ (m:ℝ) := seed.trans (by exact_mod_cast start)
    rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have h₁ := mul_le_mul_of_nonneg_right smallCost (show 0 ≤ (b:ℝ) by positivity)
    change _ ≤ K*s^12*b at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (scale m))
    have h₃ := mul_le_mul_of_nonneg_left root (show 0 ≤ K*s^12*b by positivity)
    have h₄ := mul_le_mul_of_nonneg_right large (show 0 ≤ s^12*s by positivity)
    change 2000*K*b*(s^12*s) ≤ s*(s^12*s) at h₄
    change _ ≤ K*s^12*b at h₁
    nlinarith only [h₂,h₃,h₄,lower, mul_nonneg (show 0 ≤ K*s^12*b by positivity) pos.le])
  let B := regionBall G (H \ (Z ∪ Y)) A (1000*b*k*(k+2))
  have big : s^44 ≤ (B.card : ℝ) := target.trans (by exact_mod_cast grow)
  refine ⟨Finset.card_pos.mp ((Nat.two_pow_pos k).trans_le grow),?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos pos)]
  have cost := mul_le_mul_of_nonneg_right totalCost (show 0 ≤ (b:ℝ)*s^2 by positivity)
  have slack := mul_le_mul_of_nonneg_right large (show 0 ≤ s^42 by positivity)
  change 2000*K*b*s^42 ≤ s*s^42 at slack
  change _ ≤ K*s^40*((b:ℝ)*s^2) at cost
  change 2*_ * _ * s^2 ≤ (1/100:ℝ)*B.card
  nlinarith only [cost,slack,big,powLe (show 43 ≤ 44 by decide),mul_nonneg (show 0 ≤ K*b by positivity) (pow_nonneg pos.le 42)]

end Erdos64.FixedOrdinaryGirth

