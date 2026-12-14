import Erdos64.ExpanderStoppedExtensions

namespace Erdos64.ExpanderExactCycles

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)

open private walkMean_sum walkMean_scale walkMean_const walkMean_mono from Erdos64.ExpanderWalkWindows

noncomputable def threeWalkMean (N : ℕ) (a b c : V) (F : List V → List V → List V → ℝ) :=
  walkMean K N a (fun xs ↦ walkMean K N b (fun ys ↦ walkMean K N c (F xs ys)))

omit [DecidableEq V] in
private theorem commute_weighted_walk (N : ℕ) (a : V) (p : V → ℝ) (F : V → List V → ℝ) :
    ∑ u,p u*walkMean K N a (F u) = walkMean K N a (fun xs ↦ ∑ u,p u*F u xs) := by
  simp only [walkMean_sum,walkMean_scale]

/-- Simultaneous disintegration for three independent trajectories. The
score can depend jointly on all three prefixes and all three endpoints. -/
theorem threeWalkMean_resample (row : ∀ u,∑ v,K u v = 1) {T L N : ℕ} (room : T+L ≤ N)
    (m : ℕ) (a b c : V) (F : List V → List V → List V → V → V → V → ℝ) :
    let P := stoppedPrefix (V := V) m T
    let E := extendedEndpoint (V := V) m T L
    threeWalkMean K N a b c (fun xs ys zs ↦ F (P xs) (P ys) (P zs) (E xs a) (E ys b) (E zs c)) =
    threeWalkMean K N a b c (fun xs ys zs ↦ ∑ u,∑ v,∑ w,
      (K^L) ((P xs).getLastD a) u*(K^L) ((P ys).getLastD b) v*(K^L) ((P zs).getLastD c) w *
      F (P xs) (P ys) (P zs) u v w) := by
  intro P E
  unfold threeWalkMean
  rw [resample_extended_endpoint K row room m a (fun x u ↦ walkMean K N b (fun ys ↦
    walkMean K N c (fun zs ↦ F x (P ys) (P zs) u (E ys b) (E zs c))))]
  congr 1
  funext xs
  rw [commute_weighted_walk]
  rw [resample_extended_endpoint K row room m b (fun y v ↦
    ∑ u,(K^L) ((P xs).getLastD a) u * walkMean K N c
      (fun zs ↦ F (P xs) y (P zs) u v (E zs c)))]
  congr 1
  funext ys
  simp_rw [commute_weighted_walk]
  rw [resample_extended_endpoint K row room m c (fun z w ↦
    ∑ v,(K^L) ((P ys).getLastD b) v * ∑ u,(K^L) ((P xs).getLastD a) u *
      F (P xs) (P ys) z u v w)]
  congr 1
  funext zs
  simp only [mul_sum, mul_assoc]
  conv_lhs => rw [sum_comm]; enter [2,v]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  dsimp [P]
  ring

/-- Read the three extension endpoints from the full traces themselves,
then draw the two bridges conditionally on those endpoints. -/
noncomputable def terminalBridgeHitMean (G : SimpleGraph V) (m T L M N : ℕ) (a b c : V)
    (U : Finset V) : ℝ :=
  let P := stoppedPrefix (V := V) m T
  let E := extendedEndpoint (V := V) m T L
  threeWalkMean K N a b c (fun xs ys zs ↦
    let A := exposedVertices G M U (P xs) (P ys) (P zs)
    let hit (p : List V) := ∃ j ∈ range (2*L+1),∃ x ∈ A,p[j]? = some x
    bridgeMean K (2*L) (E xs a) (E ys b) (fun p ↦
      bridgeMean K (2*L) (E xs a) (E zs c) (fun q ↦ eventIndicator (hit p ∨ hit q))))

theorem terminalBridgeHitMean_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (m T L M N : ℕ) (room : T+L ≤ N) (a b c : V)
    (mix : ∀ t ≥ L,∀ u v, |(Fintype.card V : ℝ)*(K^t) u v-1| ≤ 1/3)
    (U : Finset V) (net : U.card ≤ 4*L+1) :
    terminalBridgeHitMean K G m T L M N a b c U ≤
      (16/3 : ℝ)*(((2*L : ℕ)+1)*((4*L+1+3*(N+1)*rootedBallBound D M : ℕ) : ℝ)/
        (Fintype.card V : ℝ)) := by
  let F (xs ys zs : List V) (u v w : V) :=
    let hit (p : List V) := ∃ j ∈ range (2*L+1),∃ x ∈ exposedVertices G M U xs ys zs,p[j]? = some x
    bridgeMean K (2*L) u v (fun p ↦ bridgeMean K (2*L) u w (fun q ↦ eventIndicator (hit p ∨ hit q)))
  unfold terminalBridgeHitMean
  rw [threeWalkMean_resample K row room m a b c F]
  have bounded (xs : List V) (len : xs.length = N+1) :
      (stoppedPrefix m T xs).length ≤ N+1 := by simp [stoppedPrefix,len]
  unfold threeWalkMean
  apply le_trans _ (walkMean_const K row N a _).le
  apply walkMean_mono K nn
  intro xs hx
  apply le_trans _ (walkMean_const K row N b _).le
  apply walkMean_mono K nn
  intro ys hy
  apply le_trans _ (walkMean_const K row N c _).le
  apply walkMean_mono K nn
  intro zs hz
  exact pairedBridge_hits_exposed_le K symm nn row G cap M L N _ _ _ mix U _ _ _ net
    (bounded xs hx) (bounded ys hy) (bounded zs hz)

noncomputable def initialNetwork (p q : List V) : Finset V := p.toFinset ∪ q.toFinset

open private weight_nonneg from Erdos64.ExpanderWindowCovariance

private theorem bridge_le_of_bound_on_traces (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {n : ℕ} {u v : V} (pos : 0 < (K^n) u v) (F : List V → ℝ) (C : ℝ)
    (bound : ∀ tail : Fin n → V,F (u :: List.ofFn tail) ≤ C) :
    bridgeMean K n u v F ≤ C := by
  calc
    _ ≤ bridgeMean K n u v (fun _ ↦ C) := by
      unfold bridgeMean
      apply div_le_div_of_nonneg_right _ pos.le
      simp only [walkMean_eq_sum_weight]
      apply sum_le_sum
      intro tail _
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg nn _)
      apply mul_le_mul_of_nonneg_left (bound tail)
      unfold eventIndicator
      split <;> norm_num
    _ = C := by
      unfold bridgeMean
      simp_rw [mul_comm (eventIndicator _) C,walkMean_scale,walkMean_vertex K row (le_refl n)]
      field_simp

/-- Average over the two initial bridges as well. They share their first
vertex and are sampled conditionally on the three original starting sites. -/
theorem fourBridge_terminal_hits_le [Nonempty V] (symm : K.IsSymm) (nn : ∀ u v,0 ≤ K u v)
    (row : ∀ u,∑ v,K u v = 1) (G : SimpleGraph V) {D : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (m T L M N : ℕ) (room : T+L ≤ N) (a b c : V)
    (mix : ∀ t ≥ L,∀ u v, |(Fintype.card V : ℝ)*(K^t) u v-1| ≤ 1/3) :
    bridgeMean K (2*L) a b (fun p ↦ bridgeMean K (2*L) a c (fun q ↦
      terminalBridgeHitMean K G m T L M N a b c (initialNetwork p q))) ≤
      (16/3 : ℝ)*(((2*L : ℕ)+1)*((4*L+1+3*(N+1)*rootedBallBound D M : ℕ) : ℝ)/
        (Fintype.card V : ℝ)) := by
  have pos (v) : 0 < (K^(2*L)) a v := by
    have h := (abs_le.mp (mix (2*L) (by omega) a v)).1
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _) bad]
  apply bridge_le_of_bound_on_traces K nn row (pos b)
  intro p
  apply bridge_le_of_bound_on_traces K nn row (pos c)
  intro q
  apply terminalBridgeHitMean_le K symm nn row G cap m T L M N room a b c mix
  let X := (List.ofFn p).toFinset
  let Y := (List.ofFn q).toFinset
  have eq : initialNetwork (a::List.ofFn p) (a::List.ofFn q) = insert a (X ∪ Y) := by
    ext z
    simp [initialNetwork,X,Y]
  have hx : X.card ≤ 2*L := by simpa [X] using List.toFinset_card_le (List.ofFn p)
  have hy : Y.card ≤ 2*L := by simpa [Y] using List.toFinset_card_le (List.ofFn q)
  rw [eq]
  have ins := card_insert_le a (X ∪ Y)
  have un := card_union_le X Y
  omega

end Erdos64.ExpanderExactCycles
