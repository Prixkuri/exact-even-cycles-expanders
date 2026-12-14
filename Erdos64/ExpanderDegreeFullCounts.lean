import Erdos64.ExpanderDegreeRetention

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset Filter Topology
open scoped Classical
open private indicator_nn from Erdos64.ExpanderDegreeRetention
open private weightedTraceMean_add from Erdos64.ExpanderDegreeCovariance

theorem weighted_union_bound {V ι : Type*} [Fintype V] (π : V → ℝ) (K : Matrix V V ℝ)
    (nnπ : ∀ u,0 ≤ π u) (nnK : ∀ u v,0 ≤ K u v)
    (N : ℕ) (I : Finset ι) (bad : ι → List V → Prop) :
    weightedTraceMean π K N (fun zs ↦ eventIndicator (∃ j ∈ I, bad j zs)) ≤
      ∑ j ∈ I, weightedTraceMean π K N (fun zs ↦ eventIndicator (bad j zs)) := by
  rw [← weightedTraceMean_sum]
  apply weightedTraceMean_mono nnπ nnK
  intro zs
  by_cases hit : ∃ j ∈ I,bad j zs
  · rw [show eventIndicator (∃ j ∈ I,bad j zs) = 1 from if_pos hit]
    obtain ⟨j,hj,h⟩ := hit
    have le := single_le_sum (f := fun j ↦ eventIndicator (bad j zs))
      (fun j _ ↦ indicator_nn (bad j zs)) hj
    simpa only [eventIndicator,if_pos h] using le
  · rw [show eventIndicator (∃ j ∈ I,bad j zs) = 0 from if_neg hit]
    exact sum_nonneg fun j _ ↦ indicator_nn (bad j zs)

theorem degree_full_count_shortfall {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h ε C : ℝ}
    (hp : 0 < h) (ep : 0 < ε) (mind : ∀ u,3 ≤ G.degree u)
    (expand : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)
    (B D s k N : ℕ) (I : Finset ℕ) (ne : I.Nonempty)
    (room : ∀ j ∈ I, j+k ≤ N)
    (localBound : weightedTraceMean (degreeMass G) (halfLazy G) N (fun zs ↦ eventIndicator
      ((∑ j ∈ I,eventIndicator (HalfArcAtTime G B D s k k (traceWindow j (k+(B+k)) zs))) <
        ε*I.card/2)) ≤ C) :
    let ρ := Real.sqrt (degreeRate h)
    let π := degreeMass G
    let K := halfLazy G
    let E := degreeLateError ρ B D (N+1) (Fintype.card V) k (∑ z, (π z)^2)
    weightedTraceMean π K N (fun zs ↦ eventIndicator
      ((∑ j ∈ I,eventIndicator (HalfFullArcAtTime G B D s (j+k) zs)) < ε*I.card/4)) ≤ C + 4*E/ε := by
  dsimp only
  let ρ := Real.sqrt (degreeRate h)
  let π := degreeMass G
  let K := halfLazy G
  let E := degreeLateError ρ B D (N+1) (Fintype.card V) k (∑ z, (π z)^2)
  let localHit (j : ℕ) (zs : List V) := HalfArcAtTime G B D s k k (traceWindow j (k+(B+k)) zs)
  let fullHit (j : ℕ) (zs : List V) := HalfFullArcAtTime G B D s (j+k) zs
  let count (P : ℕ → List V → Prop) (zs : List V) := ∑ j ∈ I,eventIndicator (P j zs)
  let lost (j : ℕ) (zs : List V) := localHit j zs ∧ ¬ fullHit j zs
  let m : ℝ := I.card
  have mp : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ne)
  have weak : 0 < ε*m/4 := by positivity
  have ν : 0 < volume G := sum_pos (fun u _ ↦ by exact_mod_cast
    ((Nat.zero_lt_succ 2).trans_le (mind u))) univ_nonempty
  have nnπ (u : V) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) ν.le
  have totalLoss : weightedTraceMean π K N (count lost) ≤ m*E := by
    unfold count
    rw [weightedTraceMean_sum]
    calc
      _ ≤ ∑ _ ∈ I,E := sum_le_sum fun j hj ↦ weighted_lost_arc_bound G hp mind expand B D s k j N (room j hj)
      _ = m*E := by simp [m]
  have mark : weightedTraceMean π K N (fun zs ↦ eventIndicator (ε*m/4 ≤ count lost zs)) ≤ 4*E/ε := by
    have point (zs) : (ε*m/4)*eventIndicator (ε*m/4 ≤ count lost zs) ≤ count lost zs := by
      by_cases above : ε*m/4 ≤ count lost zs
      · simpa only [eventIndicator,if_pos above,mul_one] using above
      · rw [show eventIndicator (ε*m/4 ≤ count lost zs) = 0 from if_neg above,mul_zero]
        exact sum_nonneg fun j _ ↦ indicator_nn (lost j zs)
    have loss := weightedTraceMean_mono nnπ (halfLazy_nonneg G) N point
    rw [weightedTraceMean_scale] at loss
    have le := (le_div_iff₀' weak).mpr (loss.trans totalLoss)
    convert le using 1
    field_simp [mp.ne',ep.ne']
  have split (zs) : eventIndicator (count fullHit zs < ε*m/4) ≤
      eventIndicator (count localHit zs < ε*m/2) + eventIndicator (ε*m/4 ≤ count lost zs) := by
    by_cases bad : count fullHit zs < ε*m/4
    · by_cases localBad : count localHit zs < ε*m/2
      · simp only [eventIndicator,if_pos bad,if_pos localBad]
        apply le_add_of_nonneg_right
        split <;> norm_num
      · have compare : count localHit zs ≤ count fullHit zs + count lost zs := by
          unfold count
          rw [← sum_add_distrib]
          apply sum_le_sum
          intro j _
          by_cases a : localHit j zs <;> by_cases b : fullHit j zs <;>
            simp [eventIndicator,lost,a,b]
        have many : ε*m/4 ≤ count lost zs := by linarith [le_of_not_gt localBad]
        simp [eventIndicator,bad,localBad,many]
    · rw [show eventIndicator (count fullHit zs < ε*m/4) = 0 from if_neg bad]
      exact add_nonneg (indicator_nn _) (indicator_nn _)
  have le := weightedTraceMean_mono nnπ (halfLazy_nonneg G) N split
  rw [weightedTraceMean_add] at le
  exact le.trans (add_le_add localBound mark)

theorem exists_degree_joint_full_arc_bound {α A η h : ℝ} {m : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B D : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ (N : ℕ) (periods : Finset (Finset ℕ)), (∀ I ∈ periods,I.Nonempty) →
        (∀ I ∈ periods,∀ j ∈ I,j+(k+(B+k)) ≤ N) →
        let w := k+(B+k)
        let ρ := Real.sqrt (degreeRate h)
        let π := degreeMass (H (f i))
        let K := halfLazy (H (f i))
        let E := degreeLateError ρ B D (N+1) (n (f i)) k (∑ z, (π z)^2)
        weightedTraceMean π K N (fun zs ↦ eventIndicator (∃ s ∈ S,∃ I ∈ periods,
          (∑ j ∈ I,eventIndicator (HalfFullArcAtTime (H (f i)) B D s (j+k) zs)) < ε*I.card/4)) ≤
          S.card * ∑ I ∈ periods,((8*((w:ℝ) + 1/(1-ρ))) / (ε^2 * I.card) + 4*E/ε) := by
  obtain ⟨f,S,B,D,ε,mono,ne,gcd,sp,ep,all⟩ :=
    exists_degree_concentrated_arc_windows ha hl he hp H mind mom dense orders conn deleted expand
  refine ⟨f,S,B,D,ε,mono,ne,gcd,sp,ep,fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro N periods pne room
  dsimp only
  let G := H (f i)
  let π := degreeMass G
  let K := @halfLazy _ _ (instDecidableEqFin (n (f i))) G _
  have ν : 0 < volume G := sum_pos (fun u _ ↦ by exact_mod_cast
    ((Nat.zero_lt_succ 2).trans_le (mind (f i) u))) univ_nonempty
  have nnπ (u) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) ν.le
  have nnK (u v) : 0 ≤ K u v := @halfLazy_nonneg _ _ (instDecidableEqFin (n (f i))) G _ u v
  let bad (s : ℕ) (I : Finset ℕ) (zs : List (Fin (n (f i)))) :=
    (∑ j ∈ I,eventIndicator (HalfFullArcAtTime G B D s (j+k) zs)) < ε*I.card/4
  apply (weighted_union_bound π K nnπ nnK N S (fun s zs ↦ ∃ I ∈ periods,bad s I zs)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  apply (weighted_union_bound π K nnπ nnK N periods (bad s)).trans
  apply sum_le_sum
  intro I hI
  have interior (j) (hj : j ∈ I) : j+k ≤ N := by
    have := room I hI j hj
    omega
  have lower := hi s hs N I (pne I hI) (room I hI)
  have le := @degree_full_count_shortfall _ _ (instDecidableEqFin (n (f i))) _ G _
    h ε _ hp ep (mind (f i)) (expand (f i)) B D s k N I (pne I hI) interior lower
  simpa only [Fintype.card_fin] using le

/-- Choose the finite window horizon before passing along the graph sequence.
The two different size terms use vertex number and stationary collision mass
respectively. -/
theorem eventually_degreeLateError_lt {ρ τ : ℝ} (nn : 0 ≤ ρ) (small : ρ < 1)
    (B D : ℕ) (pos : 0 < τ) {L n : ℕ → ℕ} {χ : ℕ → ℝ}
    (linear : Tendsto (fun i ↦ (L i : ℝ)/n i) atTop (𝓝 0))
    (quadratic : Tendsto (fun i ↦ (L i : ℝ)^2*χ i) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, degreeLateError ρ B D (L i) (n i) k (χ i) < τ := by
  let M : ℝ := rootedBallBound D (2*B)
  let a := 2*M*(D/3 : ℝ)
  let b := (B : ℝ)+1
  let c := (2*M*Real.sqrt D + 2*b*(1/(1-ρ))) / (1-ρ)
  have tail := ((tendsto_pow_atTop_nhds_zero_of_lt_one nn small).mul_const ρ).const_mul c
  simp only [zero_mul,mul_zero] at tail
  have size := (linear.const_mul a).add (quadratic.const_mul b)
  simp only [mul_zero,add_zero] at size
  filter_upwards [(tendsto_order.mp tail).2 (τ/2) (by positivity)] with k hk
  filter_upwards [(tendsto_order.mp size).2 (τ/2) (by positivity)] with i hi
  have eq : degreeLateError ρ B D (L i) (n i) k (χ i) =
      (a*((L i : ℝ)/n i) + b*((L i : ℝ)^2*χ i)) + c*(ρ^k*ρ) := by
    unfold degreeLateError a b c M
    rw [pow_succ]
    ring
  rw [eq]
  exact (add_lt_add hi hk).trans_eq (by ring)

end Erdos64.ExpanderDegreeMoments
