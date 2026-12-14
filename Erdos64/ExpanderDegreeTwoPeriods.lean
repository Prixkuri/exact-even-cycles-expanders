import Erdos64.ExpanderDegreeClosingBounds
import Erdos64.ExpanderDegreeWindowScales

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset Filter Topology
open scoped Classical
open private positiveVolume from Erdos64.ExpanderDegreePairCollisions

noncomputable def degreeClosingCostFactor (r D : ℕ) : ℝ :=
  7*(1+2*(rootedBallBound D (2*r) : ℝ)*D/3) +
    56*(1+(rootedBallBound D r : ℝ)*D/3)+64

theorem degreeClosingCollisionCost_le (r D L N n : ℕ) {χ : ℝ}
    (room : L ≤ N) (lower : 1/(n:ℝ) ≤ χ) (nn : 0 ≤ χ) :
    degreeClosingCollisionCost r D L N n χ ≤ degreeClosingCostFactor r D * ((N:ℝ)+1)^2 * χ := by
  let X := (N:ℝ)+1
  let W : ℝ := ((2*L : ℕ):ℝ)+1
  let c := (rootedBallBound D r : ℝ)*D/3
  let e := (1 + 2*(rootedBallBound D (2*r) : ℝ)*(D:ℝ)/3)*χ
  let d := rootedBallBound D r * ((D : ℝ)/(3*n))
  have wn : 0 ≤ W := by dsimp [W]; positivity
  have xn : 0 ≤ X := by dsimp [X]; positivity
  have dn : 0 ≤ d := by dsimp [d]; positivity
  have cn : 0 ≤ c := by dsimp [c]; positivity
  have wle : W ≤ 2*X := by
    have le : (L:ℝ) ≤ N := Nat.cast_le.mpr room
    dsimp [W,X]
    push_cast
    linarith
  have dle : d ≤ c*χ := by
    have eq : d = c * (1/(n:ℝ)) := by dsimp [c,d]; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left lower cn
  change 7*X^2*e + 12*X*W*(χ+d) + (16/3)*W*(3*W*χ+3*X*(χ+d)) ≤ _
  calc
    _ ≤ 7*X^2*e + 12*X*(2*X)*(χ+c*χ) + (16/3)*(2*X)*(3*(2*X)*χ+3*X*(χ+c*χ)) := by
      gcongr
    _ = _ := by unfold degreeClosingCostFactor X e c; ring

theorem degree_two_period_error_small {ρ ε : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1) (ep : 0 < ε)
    (B D c : ℕ) (cp : 0 < c) {N n : ℕ → ℕ} {χ : ℕ → ℝ}
    (linear : Tendsto (fun i ↦ ((N i+1 : ℕ) : ℝ)/n i) atTop (𝓝 0))
    (quadratic : Tendsto (fun i ↦ ((N i+1 : ℕ) : ℝ)^2*χ i) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃ r : ℕ, 0 < r ∧ ∀ᶠ i in atTop,
      ∀ periods : Finset (Finset ℕ), periods.card ≤ 2 → (∀ I ∈ periods,r ≤ I.card) →
      (c : ℝ)*∑ I ∈ periods,
        (8*(((k+(B+k) : ℕ) : ℝ)+1/(1-ρ))/(ε^2*I.card) +
        4*degreeLateError ρ B D (N i+1) (n i) k (χ i)/ε) ≤ 1/6 := by
  have cpos : 0 < (c:ℝ) := Nat.cast_pos.mpr cp
  let δ := 1/(24*(c:ℝ))
  have dp : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_degreeLateError_lt hn hlt B D (show 0 < δ*ε/4 by positivity)
    linear quadratic] with k hk
  let W := 8*(((k+(B+k) : ℕ) : ℝ)+1/(1-ρ))
  obtain ⟨r,hr⟩ := exists_nat_gt (W/(ε^2*δ))
  refine ⟨r+1,by omega,?_⟩
  filter_upwards [hk] with i hi
  intro periods two big
  have single (I) (hI : I ∈ periods) :
      W/(ε^2*I.card)+4*degreeLateError ρ B D (N i+1) (n i) k (χ i)/ε ≤ 2*δ := by
    have enough := big I hI
    have ip : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (by omega)
    have bound : (r:ℝ) ≤ I.card := Nat.cast_le.mpr (by omega)
    have var := (div_lt_iff₀ (by positivity : 0 < ε^2*δ)).mp (hr.trans_le bound)
    have v : W/(ε^2*I.card) ≤ δ := (div_le_iff₀ (by positivity)).2 (by linarith)
    have e : 4*degreeLateError ρ B D (N i+1) (n i) k (χ i)/ε ≤ δ := (div_le_iff₀ ep).2 (by linarith)
    linarith
  apply (mul_le_mul_of_nonneg_left (sum_le_sum single) cpos.le).trans
  simp only [sum_const,nsmul_eq_mul]
  have two' : (periods.card:ℝ) ≤ 2 := Nat.cast_le.mpr two
  calc
    _ ≤ (c:ℝ)*(2*(2*δ)) := by gcongr
    _ = _ := by dsimp [δ]; field_simp; ring

def degreePeriodShortfall {V : Type} [Fintype V] (G : SimpleGraph V) (B D k : ℕ) (ε : ℝ)
    (S : Finset ℕ) (periods : Finset (Finset ℕ)) (zs : List V) : Prop :=
  ∃ s ∈ S,∃ I ∈ periods,(∑ j ∈ I,eventIndicator (HalfFullArcAtTime G B D s (j+k) zs)) < ε*I.card/4

theorem exists_degree_two_period_closing_samples {α A η h : ℝ} {m₀ : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (orders : Tendsto n atTop atTop) (eligible : ∀ i, DegreeEligible (H i) α A h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B D : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S,0 < s) ∧ 0 < ε ∧
      ∀ N : ℕ → ℕ,
        Tendsto (fun i ↦ ((N i+1 : ℕ) : ℝ)^2*(∑ u,(degreeMass (H (f i)) u)^2)) atTop (𝓝 0) →
        ∃ k r : ℕ, 0 < r ∧ ∀ᶠ i in atTop,
          ∀ m T L (periods : Finset (Finset ℕ)), T+L ≤ N i →
          RelativeMixing (degreeMass (H (f i))) (halfLazy (H (f i))) L →
          periods.card ≤ 2 → (∀ I ∈ periods,r ≤ I.card) →
          (∀ I ∈ periods,∀ j ∈ I,j+(k+(B+k)) ≤ N i) →
          ∃ a b c s,s.Valid (halfLazy (H (f i))) m T L (N i) a b c ∧
            ¬degreeClosingBad (H (f i)) B D m T L (N i)
              (degreePeriodShortfall (H (f i)) B D k ε S periods) s := by
  have mind (i) := (eligible i).2.2.2.1
  have moment (i) := (eligible i).2.2.2.2.1
  have expand (i) := (eligible i).2.2.2.2.2.1
  obtain ⟨f,S,B,D,ε,mono,ne,gcd,spos,ep,bound⟩ :=
    exists_degree_joint_full_arc_bound ha hl he hp H mind moment (fun i ↦ (eligible i).2.2.2.2.2.2)
      orders (fun i ↦ (eligible i).2.1) (fun i ↦ (eligible i).2.2.1) expand
  refine ⟨f,S,B,D,ε,mono,ne,gcd,spos,ep,fun N quadratic ↦ ?_⟩
  let χ (i : ℕ) := ∑ u,(degreeMass (H (f i)) u)^2
  let ρ := Real.sqrt (degreeRate h)
  have small : ρ < 1 := by
    have rate := degreeRate_bounds hp
    dsimp [ρ]
    nlinarith [Real.sq_sqrt rate.1.le,Real.sqrt_nonneg (degreeRate h)]
  have linear := degree_horizon_linear_small (L := fun i ↦ N i+1) (fun i ↦ H (f i))
    (fun i ↦ mind (f i)) quadratic
  obtain ⟨k,r,rp,estimate⟩ := (degree_two_period_error_small (Real.sqrt_nonneg _) small ep B D S.card
    ne.card_pos linear quadratic).exists
  have vanish := quadratic.const_mul (degreeClosingCostFactor B D)
  simp only [mul_zero] at vanish
  refine ⟨k,r,rp,?_⟩
  filter_upwards [estimate,bound k,(tendsto_order.mp vanish).2 (1/2) (by norm_num)] with i hi hb hc
  intro m T L periods room mix two big fits
  let G := H (f i)
  let π := degreeMass G
  let K := @halfLazy _ _ (instDecidableEqFin (n (f i))) G _
  letI : DecidableEq (Fin (n (f i))) := instDecidableEqFin _
  have plus (u : Fin (n (f i))) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind (f i) u)
  have ν := positiveVolume G (mind (f i))
  have πpos (u) : 0 < π u := div_pos (Nat.cast_pos.mpr (plus u)) ν
  have πnn (u) : 0 ≤ π u := (πpos u).le
  have mass : ∑ u,π u = 1 := degreeMass_sum G ν
  let bad := degreePeriodShortfall G B D k ε S periods
  have nnK : ∀ u v,0 ≤ K u v := halfLazy_nonneg G
  have row : ∀ u,∑ v,K u v = 1 := fun u ↦ halfLazy_row G u (plus u)
  have pos (u v) : 0 < (K^(2*L)) u v := mix.bridge_pos πpos u v
  apply exists_valid_of_weightedClosingMean_lt π K πnn mass nnK row pos
  apply (degreeClosingBad_bound G (mind (f i)) room mix bad).trans_lt
  have prob := (hb (N i) periods (fun I hI ↦ card_pos.mp (rp.trans_le (big I hI))) fits).trans
    (hi periods two big)
  have lower : 1/(Fintype.card (Fin (n (f i))) : ℝ) ≤ χ i := degreeCollisionMass_lower G (mind (f i))
  have cost := (degreeClosingCollisionCost_le B D L (N i) (Fintype.card (Fin (n (f i))))
    (by omega) lower (by dsimp [χ]; positivity)).trans_lt
      (by simpa only [Nat.cast_add,Nat.cast_one,mul_assoc] using hc)
  change weightedTraceMean π K (N i) (fun zs ↦ eventIndicator (bad zs)) ≤ 1/6 at prob
  linarith only [prob,cost]

end Erdos64.ExpanderDegreeMoments
