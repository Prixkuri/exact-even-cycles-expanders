import Erdos64.ExpanderClosingSamples

namespace Erdos64.ExpanderExactCycles

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (K : Matrix V V ℝ)

omit [DecidableEq V] [Nonempty V] in
private theorem uniform_mono {F J : V → ℝ} (h : ∀ v,F v ≤ J v) :
    uniformVertexMean F ≤ uniformVertexMean J :=
  div_le_div_of_nonneg_right (sum_le_sum fun v _ ↦ h v) (Nat.cast_nonneg _)

omit [DecidableEq V] [Nonempty V] in
private theorem uniform_add (F J : V → ℝ) :
    uniformVertexMean (fun v ↦ F v+J v) = uniformVertexMean F + uniformVertexMean J := by
  simp only [uniformVertexMean,sum_add_distrib,add_div]

omit [Nonempty V] in
theorem closing_union_le (nn : ∀ u v,0 ≤ K u v) {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v)
    (P Q : ClosingSample V → Prop) :
    stationaryClosingMean K m T L N (fun s ↦ eventIndicator (P s ∨ Q s)) ≤
    stationaryClosingMean K m T L N (fun s ↦ eventIndicator (P s)) +
    stationaryClosingMean K m T L N (fun s ↦ eventIndicator (Q s)) := by
  unfold stationaryClosingMean
  simp_rw [← uniform_add,← closingMean_add]
  apply uniform_mono; intro a
  apply uniform_mono; intro b
  apply uniform_mono; intro c
  apply closingMean_supported_mono K nn _ _ _ pos
  intro s _
  by_cases p : P s <;> by_cases q : Q s <;> simp [eventIndicator,p,q]

def anyWalk (P : List V → Prop) (s : ClosingSample V) : Prop := P s.first ∨ P s.second ∨ P s.third

def anyPair (P : List V → List V → Prop) (s : ClosingSample V) : Prop :=
  P s.first s.second ∨ P s.first s.third ∨ P s.second s.third

open private stationary_const from Erdos64.ExpanderWindowCovariance

theorem anyWalk_mass_le (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v) (P : List V → Prop) :
    stationaryClosingMean K m T L N (fun s ↦ eventIndicator (anyWalk P s)) ≤
      3*stationaryTraceMean K N (fun xs ↦ eventIndicator (P xs)) := by
  apply (closing_union_le K nn pos _ _).trans
  apply (add_le_add_left (closing_union_le K nn pos _ _) _).trans
  have marginal := stationaryClosingMean_walks K symm row (m := m) (T := T) (N := N) pos
  rw [marginal (fun xs _ _ ↦ eventIndicator (P xs)),marginal (fun _ ys _ ↦ eventIndicator (P ys)),
    marginal (fun _ _ zs ↦ eventIndicator (P zs))]
  simp only [stationary_const symm row]
  linarith

theorem anyPair_mass_le (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v) (P : List V → List V → Prop) :
    stationaryClosingMean K m T L N (fun s ↦ eventIndicator (anyPair P s)) ≤
      3*stationaryTraceMean K N (fun xs ↦ stationaryTraceMean K N (fun ys ↦ eventIndicator (P xs ys))) := by
  apply (closing_union_le K nn pos _ _).trans
  apply (add_le_add_left (closing_union_le K nn pos _ _) _).trans
  have marginal := stationaryClosingMean_walks K symm row (m := m) (T := T) (N := N) pos
  rw [marginal (fun xs ys _ ↦ eventIndicator (P xs ys)),marginal (fun xs _ zs ↦ eventIndicator (P xs zs)),
    marginal (fun _ ys zs ↦ eventIndicator (P ys zs))]
  simp only [stationary_const symm row]
  linarith

open private bridge_le_of_bound_on_traces from Erdos64.ExpanderThreeStoppedWalks
open private bridge_const from Erdos64.ExpanderPairedBridges
open private walkMean_const walkMean_add walkMean_mono from Erdos64.ExpanderWalkWindows

def initialHit (G : SimpleGraph V) (M L N : ℕ) (s : ClosingSample V) : Prop :=
  anyWalk (hitsAt (Ioc L N) (networkNeighborhood G M (initialNetwork s.initialLeft s.initialRight))) s

theorem initialHit_mass_le (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v) (G : SimpleGraph V) {D : ℕ}
    (cap : ∀ u,G.degree u ≤ D) (M : ℕ)
    (mix : ∀ j ≥ L,∀ a x, |(Fintype.card V : ℝ)*(K^j) a x-1| ≤ 1/3) :
    stationaryClosingMean K m T L N (fun s ↦ eventIndicator (initialHit G M L N s)) ≤
      3*((N+1 : ℝ)*((4*L+1 : ℕ) : ℝ)*(rootedBallBound D M : ℝ)*(4/(3*(Fintype.card V : ℝ)))) := by
  apply uniformVertexMean_le; intro a
  apply uniformVertexMean_le; intro b
  apply uniformVertexMean_le; intro c
  apply bridge_le_of_bound_on_traces K nn row (pos a b); intro p
  apply bridge_le_of_bound_on_traces K nn row (pos a c); intro q
  let U := initialNetwork (a::List.ofFn p) (a::List.ofFn q)
  have size : U.card ≤ 4*L+1 := by
    let X := (List.ofFn p).toFinset
    let Y := (List.ofFn q).toFinset
    have eq : U = insert a (X ∪ Y) := by ext; simp [U,initialNetwork,X,Y]
    have hx : X.card ≤ 2*L := by simpa [X] using List.toFinset_card_le (List.ofFn p)
    have hy : Y.card ≤ 2*L := by simpa [Y] using List.toFinset_card_le (List.ofFn q)
    rw [eq]; have := card_insert_le a (X ∪ Y); have := card_union_le X Y; omega
  let P := hitsAt (Ioc L N) (networkNeighborhood G M U)
  let h (xs : List V) := eventIndicator (P xs)
  change threeWalkMean K N a b c _ ≤ _
  simp only [initialHit,anyWalk,bridge_const K row (pos ..)]
  change threeWalkMean K N a b c (fun xs ys zs ↦ eventIndicator (P xs ∨ P ys ∨ P zs)) ≤ _
  calc
    _ ≤ threeWalkMean K N a b c (fun xs ys zs ↦ h xs + h ys + h zs) := by
      apply walkMean_mono K nn; intro xs _
      apply walkMean_mono K nn; intro ys _
      apply walkMean_mono K nn; intro zs _
      by_cases x : P xs <;> by_cases y : P ys <;> by_cases z : P zs <;> norm_num [h,eventIndicator,x,y,z]
    _ = walkMean K N a h + walkMean K N b h + walkMean K N c h := by
      simp only [threeWalkMean,walkMean_add,walkMean_const K row]
    _ ≤ _ := by
      have est (u : V) := walk_hits_initialNetwork_le K nn row G cap M L N u U size mix
      linarith only [est a,est b,est c]

def terminalHit (G : SimpleGraph V) (m T L M : ℕ) (s : ClosingSample V) : Prop :=
  let P := stoppedPrefix (V := V) m T
  let A := exposedVertices G M (initialNetwork s.initialLeft s.initialRight)
    (P s.first) (P s.second) (P s.third)
  hitsAt (range (2*L+1)) A s.terminalLeft ∨ hitsAt (range (2*L+1)) A s.terminalRight

def closingBad (G : SimpleGraph V) (m T L M N : ℕ) (shortfall : List V → Prop) (s : ClosingSample V) : Prop :=
  anyWalk shortfall s ∨
  anyWalk (fun xs ↦ ∃ i ∈ range (N+1),lateReturnNearStart G (2*M) L (N-i) (xs.drop i)) s ∨
  anyPair (fun xs ys ↦ hitsAt (range (N+1)) (networkNeighborhood G (2*M) xs.toFinset) ys) s ∨
  initialHit G M L N s ∨ terminalHit G m T L M s

noncomputable def closingCollisionCost (D M L N n : ℕ) : ℝ :=
  3*((N+1 : ℝ)^2*rootedBallBound D (2*M)*(4/(3*(n : ℝ)))) +
  3*((N+1 : ℝ)^2*rootedBallBound D (2*M)/(n : ℝ)) +
  3*((N+1 : ℝ)*((4*L+1 : ℕ) : ℝ)*(rootedBallBound D M : ℝ)*(4/(3*(n : ℝ)))) +
  (16/3 : ℝ)*(((2*L : ℕ)+1)*((4*L+1+3*(N+1)*rootedBallBound D M : ℕ) : ℝ)/(n : ℝ))

theorem closingBad_mass_le (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D) (m T L M N : ℕ) (room : T+L ≤ N)
    (mix : ∀ j ≥ L,∀ a x, |(Fintype.card V : ℝ)*(K^j) a x-1| ≤ 1/3) (shortfall : List V → Prop) :
    stationaryClosingMean K m T L N (fun s ↦ eventIndicator (closingBad G m T L M N shortfall s)) ≤
      3*stationaryTraceMean K N (fun xs ↦ eventIndicator (shortfall xs)) +
        closingCollisionCost D M L N (Fintype.card V) := by
  have pos (u v) : 0 < (K^(2*L)) u v := by
    have lo := (abs_le.mp (mix (2*L) (by omega) u v)).1
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _) h]
  have U := closing_union_le K nn (m := m) (T := T) (N := N) pos
  apply (U _ _).trans
  apply (add_le_add (anyWalk_mass_le K symm nn row pos shortfall) (U _ _)).trans
  have same := (anyWalk_mass_le K symm nn row (m := m) (T := T) pos _).trans
    (mul_le_mul_of_nonneg_left (same_walk_close_le K symm nn row G cap (2*M) L N mix) (by norm_num : (0:ℝ) ≤ 3))
  have pairs := (anyPair_mass_le K symm nn row (m := m) (T := T) pos _).trans
    (mul_le_mul_of_nonneg_left (distinct_walks_close_le K symm nn row G cap (2*M) N) (by norm_num : (0:ℝ) ≤ 3))
  apply add_le_add_left
  apply (add_le_add same (U _ _)).trans
  apply (add_le_add_left (add_le_add pairs (U _ _)) _).trans
  have start := initialHit_mass_le K nn row (m := m) (T := T) (N := N) pos G cap M mix
  have finish := fun a b c ↦ fourBridge_terminal_hits_le K symm nn row G cap m T L M N room a b c mix
  have last := uniformVertexMean_le (fun a ↦ uniformVertexMean_le (fun b ↦ uniformVertexMean_le (finish a b)))
  exact (add_le_add_left (add_le_add_left (add_le_add start last) _) _).trans_eq (by unfold closingCollisionCost; ring)

/-- With L bounded by the walk horizon, every collision term vanishes
under the paper's square-root scaling; no extra logarithm is required. -/
theorem closingCollisionCost_le (D M L N n : ℕ) (room : L ≤ N) (hn : 0 < n) :
    closingCollisionCost D M L N n ≤
      (7*(rootedBallBound D (2*M) : ℝ)+48*rootedBallBound D M+43)*((N+1 : ℝ)^2/n) := by
  let X := (N+1 : ℝ)
  let b := (rootedBallBound D M : ℝ)
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have bp : 0 ≤ b := Nat.cast_nonneg _
  have one : 4*(L:ℝ)+1 ≤ 4*X := by dsimp [X]; exact_mod_cast (show 4*L+1 ≤ 4*(N+1) by omega)
  have two : 2*(L:ℝ)+1 ≤ 2*X := by dsimp [X]; exact_mod_cast (show 2*L+1 ≤ 2*(N+1) by omega)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one xp) bp
  have h2 := mul_le_mul two (add_le_add_right one (3*X*b))
    (by positivity : 0 ≤ 4*(L:ℝ)+1+3*X*b) (by positivity : 0 ≤ 2*X)
  unfold closingCollisionCost
  push_cast
  dsimp [X,b] at h1 h2
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  nlinarith only [h1,h2,sq_nonneg ((N:ℝ)+1)]

end Erdos64.ExpanderExactCycles
