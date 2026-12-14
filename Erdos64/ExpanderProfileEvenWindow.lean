import Erdos64.ExpanderEvenWindow
import Erdos64.ExpanderProfileLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical

/-- The bounded-degree, two-connected setting with an expansion profile and a
positive vertex density on short cycles. -/
def ProfileEligible {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (p : ℕ → ℝ)
    (η : ℝ) (m₀ : ℕ) : Prop :=
  3 ≤ n ∧ G.Connected ∧ (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) ∧
    (∀ u, 3 ≤ G.degree u ∧ G.degree u ≤ D) ∧ EdgeExpansionProfile G p ∧
    η*n ≤ ({u | RootOnShortCycle G u m₀} : Set (Fin n)).ncard

/-- Every even target between the two stated scale bounds occurs. -/
def ExactProfileEvenCycleWindow (D : ℕ) (p : ℕ → ℝ) (η : ℝ) (m₀ : ℕ)
    (scale : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
    ProfileEligible G D p η m₀ → ∀ P : ℕ, Even P → C * scale n ≤ P →
      (P : ℝ) ≤ c * Real.sqrt n → HasCycleLength G P

private theorem exists_missing_profile_lengths {D m₀ : ℕ} {p : ℕ → ℝ} {η : ℝ}
    {scale : ℕ → ℝ} (failure : ¬ ExactProfileEvenCycleWindow D p η m₀ scale) :
    ∃ (n : ℕ → ℕ) (H : ∀ j, SimpleGraph (Fin (n j))) (P : ℕ → ℕ),
      ∀ j, j+2 ≤ n j ∧ ProfileEligible (H j) D p η m₀ ∧ Even (P j) ∧
        ((j : ℝ)+1)*scale (n j) ≤ P j ∧ ((j : ℝ)+1)*P j ≤ Real.sqrt (n j) ∧
        ¬ HasCycleLength (H j) (P j) := by
  have missing (j : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (P : ℕ),
      j+2 ≤ n ∧ ProfileEligible G D p η m₀ ∧ Even P ∧
        ((j : ℝ)+1)*scale n ≤ P ∧ ((j : ℝ)+1)*P ≤ Real.sqrt n ∧ ¬ HasCycleLength G P := by
    by_contra! none
    have pos : (0 : ℝ) < (j : ℝ)+1 := by positivity
    apply failure
    refine ⟨(j : ℝ)+1, pos, 1/((j : ℝ)+1), by positivity, j+2, ?_⟩
    intro n hn G eligible P even lo hi
    apply none n G P hn eligible even lo
    rw [one_div, inv_mul_eq_div] at hi
    simpa only [mul_comm] using (le_div_iff₀ pos).mp hi
  choose n H P facts using missing
  exact ⟨n,H,P,facts⟩

/-- A summable heat envelope, and relative mixing and inverse gap bounded on
the same order scale, suffice for the exact window. -/
theorem exact_profile_even_cycle_window_of_bounds
    {D m₀ : ℕ} {p : ℕ → ℝ} {η : ℝ} (dp : 0 < D) (ηpos : 0 < η)
    (anti : Antitone p) (pos : ∀ n > 0, 0 < p n)
    {scale : ℕ → ℝ} (grows : Tendsto scale atTop atTop)
    {c₀ : ℝ} (cn : 0 ≤ c₀) {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t))
    (heat : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 0 < n → (∀ u,G.degree u ≤ D) →
      EdgeExpansionProfile G p → ∀ t u v, (lazyKernel G D ^ t) u v ≤ c₀/n+envelope t)
    {Cgap : ℝ}
    (gapBound : ∀ n > 0, 1/(1-mixingRate D (p n)) ≤ Cgap*scale n)
    {Cmix : ℝ} (cm : 0 < Cmix)
    (mix : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 0 < n → (∀ u,G.degree u ≤ D) →
      EdgeExpansionProfile G p → ∀ t : ℕ, Cmix*scale n ≤ t →
        ∀ u v, |(n:ℝ)*(lazyKernel G D ^ t) u v-1| ≤ 1/3) :
    ExactProfileEvenCycleWindow D p η m₀ scale := by
  classical
  by_contra failure
  obtain ⟨n,H,P,hyp⟩ := exists_missing_profile_lengths failure
  have np (j : ℕ) : 0 < n j := by have := (hyp j).1; omega
  letI (j : ℕ) : Nonempty (Fin (n j)) := ⟨⟨0,np j⟩⟩
  have orders : Tendsto n atTop atTop := tendsto_atTop.mpr fun t ↦
    (eventually_ge_atTop t).mono fun j hj ↦ by have := (hyp j).1; omega
  have eligible j := (hyp j).2.1
  have low j := (hyp j).2.2.2.1
  have high j := (hyp j).2.2.2.2.1
  have cap (j : ℕ) (u : Fin (n j)) := ((eligible j).2.2.2.1 u).2
  have minimum (j : ℕ) (u : Fin (n j)) := ((eligible j).2.2.2.1 u).1
  have profile (j : ℕ) := (eligible j).2.2.2.2.1
  have density (j : ℕ) := (eligible j).2.2.2.2.2
  have expansion (i : ℕ) (T : Finset (Fin (n i))) (small : 2*T.card ≤ n i) :
      p (n i)*(T.card:ℝ) ≤ (cutEdges (H i) (T:Set _)).ncard := by
    simpa only [Fintype.card_fin] using
      (profile i).uniform (H i) anti T (by simpa only [Fintype.card_fin] using small)
  have heat' (i : ℕ) := heat (H i) (np i) (cap i) (profile i)
  have vanish : Tendsto (fun i ↦ c₀/(n i : ℝ)) atTop (𝓝 0) := by
    have inv : Tendsto (fun i ↦ (n i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp orders)
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul c₀
  obtain ⟨f,S,B,δ,mono,ne,gcd,spos,δp,dense⟩ :=
    exists_dense_finite_ports_of_heat_envelope H ηpos orders cap minimum
      (fun i ↦ (eligible i).2.1) (fun i ↦ (eligible i).2.2.1) density vanish nn summable heat'
  obtain ⟨M,hit⟩ := exists_increment_threshold (S : Set ℕ) spos
  obtain ⟨ε,ep,sampleAt⟩ := exists_two_period_closing_samples_of_dense_ports H dp cap
    (fun i ↦ pos _ (np i)) expansion nn summable cn heat' f ne B δp dense
  obtain ⟨A,apos,packingDensity⟩ := exists_density_multiplier ep
  have scaleGrowth := grows.comp orders
  have pp : ∀ᶠ j in atTop,0 < P j := by
    filter_upwards [scaleGrowth.eventually_ge_atTop 1] with j hj
    have positive : (0:ℝ) < ((j:ℝ)+1)*scale (n j) :=
      mul_pos (by positivity) (zero_lt_one.trans_le hj)
    exact Nat.cast_pos.mp (positive.trans_le (low j))
  let N i := 8*A*P (f i)
  have small : Tendsto (fun i ↦ ((N i:ℝ)+1)^2/n (f i)) atTop (𝓝 0) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using
      (missing_length_horizon_small np pp high (8*A)).comp mono.tendsto_atTop
  obtain ⟨k,r,rp,⟨R,Rp,rBounds⟩,samples⟩ := sampleAt N small
  let L (i : ℕ) := ⌈Cmix*scale (n (f i))⌉₊
  let copies := A*(S.card*18*rootedBallBound D (B+B))
  let scale' (i : ℕ) := scale (n (f i))
  have scaleSub : Tendsto scale' atTop atTop := scaleGrowth.comp mono.tendsto_atTop
  have cut : ∀ᶠ i in atTop, M+1 ≤ L i := by
    filter_upwards [scaleSub.eventually_ge_atTop (((M:ℝ)+1)/Cmix)] with i hi
    have h : (M:ℝ)+1 ≤ Cmix*scale' i := by simpa only [mul_comm] using (div_le_iff₀ cm).mp hi
    exact_mod_cast h.trans (Nat.le_ceil (Cmix*scale' i))
  have dom : ∀ᶠ i in atTop,
      (100+10*copies)*L i+(100+10*(r i+B+k+copies)) ≤ P (f i) := by
    let C := ((100+10*(copies:ℝ))*(Cmix+1) + 100 + 10*(R*(1+Cgap)+B+k+copies))
    have idx : ∀ᶠ i in atTop, C ≤ (f i : ℝ) := by
      exact (tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop).eventually_ge_atTop C
    filter_upwards [scaleSub.eventually_ge_atTop 1,idx] with i large enough
    have hn : 0 ≤ scale' i := zero_le_one.trans large
    have lb : (L i : ℝ) ≤ (Cmix+1)*scale' i := by
      have h := (Nat.ceil_lt_add_one (mul_nonneg cm.le hn)).le
      change (L i : ℝ) ≤ Cmix*scale' i+1 at h
      linarith only [h,large]
    have rb : (r i : ℝ) ≤ (R*(1+Cgap))*scale' i := by
      refine (rBounds i).trans ?_
      have g := gapBound (n (f i)) (np (f i))
      change 1/(1-mixingRate D (p (n (f i)))) ≤ Cgap*scale' i at g
      have inner : 1+1/(1-mixingRate D (p (n (f i)))) ≤ (1+Cgap)*scale' i := by
        linarith only [g,large]
      exact (mul_le_mul_of_nonneg_left inner Rp.le).trans_eq (by ring)
    have lo := low (f i)
    change ((f i:ℝ)+1)*scale' i ≤ P (f i) at lo
    have mult := mul_le_mul_of_nonneg_right enough hn
    have aa := mul_le_mul_of_nonneg_left lb (show (0:ℝ) ≤ 100+10*(copies:ℝ) by positivity)
    have bb := mul_le_mul_of_nonneg_left rb (show (0:ℝ) ≤ 10 by norm_num)
    have cc := mul_le_mul_of_nonneg_left large (show (0:ℝ) ≤ 100+10*((B:ℝ)+k+copies) by positivity)
    have goal : (100+10*(copies:ℝ))*(L i : ℝ)+(100+10*((r i:ℝ)+B+k+copies)) ≤ P (f i) := by
      dsimp [C] at mult
      nlinarith only [aa,bb,cc,mult,lo,hn]
    exact_mod_cast goal
  obtain ⟨i, ⟨⟨sample,dominated⟩,hcut⟩,hp'⟩ :=
    (samples.and dom |>.and cut |>.and (mono.tendsto_atTop.eventually pp)).exists
  let p' := P (f i)
  let I := earlyStarts (p'/10) (L i) B k
  let J := lateStarts (N i) k
  obtain ⟨earlySize,lateSize,margin,early,late,fits⟩ := two_period_geometry_of_dominance apos dominated
  have room : L i ≤ N i := by
    have pN : p' ≤ N i := by
      change p' ≤ 8*A*p'
      simpa using Nat.mul_le_mul_right p' (show 1 ≤ 8*A by omega)
    change p'/10+2*L i < p'/2-7*L i at margin
    omega
  have big : ∀ U ∈ ({I,J} : Finset (Finset ℕ)), r i ≤ U.card := by
    intro U hu
    rcases mem_insert.mp hu with rfl | hj
    · exact (Nat.le_add_right ..).trans earlySize
    · obtain rfl := mem_singleton.mp hj
      exact (Nat.le_add_right ..).trans lateSize
  have mixed (j) (hj : L i ≤ j) :
      ∀ u v, |(n (f i):ℝ)*(lazyKernel (H (f i)) D ^ j) u v-1| ≤ 1/3 :=
    mix (H (f i)) (np (f i)) (cap (f i)) (profile (f i)) j
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj))
  obtain ⟨a,b,c,s,valid,good⟩ := sample (p'/2-7*L i) (N i-L i) (L i) {I,J} (by omega)
    mixed (by exact (card_insert_le ..).trans_eq (by simp)) big fits
  have packed := closingSample_packed (H (f i)) (P := p') (Q := 18)
    S I J ne ep packingDensity (cap (f i)) s good hp' (by omega)
    (fun t ht ↦ (early t ht).2.le.trans ((Nat.le_add_right ..).trans margin.le))
    (fun t ht ↦ (late t ht).2)
    ((Nat.le_add_left ..).trans earlySize) ((Nat.le_add_left ..).trans lateSize)
  have avoids : ¬closingBad (H (f i)) (p'/2-7*L i) (N i-L i) (L i) B
      (N i) (fun _ ↦ False) s := by
    rintro (impossible | other)
    · simp [anyWalk] at impossible
    · exact good (Or.inr other)
  let data : PackedClosingData (H (f i)) D p' B 18 S :=
    ⟨L i,N i,k,a,b,c,s,room,margin,valid,avoids,early,packed⟩
  exact (hyp (f i)).2.2.2.2.2
    (data.hasCycleLength dp (cap (f i)) gcd (hyp (f i)).2.2.1 hcut hit)

/-- The exact cycle window for a polynomial profile, with exponent
`δ = 1/d` and `d > 4`. -/
theorem exact_power_profile_even_cycle_window
    {D m₀ : ℕ} {κ δ η : ℝ} (dp : 0 < D) (kp : 0 < κ) (δp : 0 < δ)
    (dim : 4*δ < 1) (ηpos : 0 < η) :
    ExactProfileEvenCycleWindow D (powerExpansionProfile κ δ) η m₀
      (fun n ↦ (n:ℝ)^(2*δ)) := by
  let γ := (κ/(5 : ℝ)^δ)^2/(64*(D:ℝ)^2)
  let e := 2*δ
  let envelope (t : ℕ) := (1+e*γ*(t/2 : ℕ))^(-1/e)
  let g := min (1/4 : ℝ) (κ^2/(32*(D:ℝ)^2))
  have gp : 0 < g := lt_min (by norm_num) (by positivity)
  have ep : 0 < e := by dsimp [e]; positivity
  have γp : 0 < γ := by dsimp [γ]; positivity
  have large : 2 < 1/e := (lt_div_iff₀ ep).mpr (by dsimp [e]; linarith)
  have δl : 2*δ ≤ 1 := by linarith
  have summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t) := by
    simpa only [envelope, neg_div] using power_profile_heat_tail_summable (mul_pos ep γp) large
  have grows : Tendsto (fun n : ℕ ↦ (n:ℝ)^e) atTop atTop :=
    (tendsto_rpow_atTop ep).comp tendsto_natCast_atTop_atTop
  obtain ⟨C,cp,mix⟩ := power_profile_relative_mixing_time kp δp δl dp
  refine exact_profile_even_cycle_window_of_bounds dp ηpos
    (powerExpansionProfile_antitone kp.le δp.le) (fun n hn ↦ by
      unfold powerExpansionProfile; positivity)
    grows (show (0:ℝ) ≤ 10 by norm_num) (fun t ↦ by dsimp [envelope]; positivity) summable
    ?_ (Cgap := 1/g) ?_ cp ?_
  · intro n G np cap profile t u v
    letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
    simpa only [Fintype.card_fin] using power_profile_heat_bound G kp δp δl dp cap profile u v t
  · intro n np
    have gap := power_profile_gap_lower kp δp.le dp np
    have pos : (0:ℝ) < (n:ℝ)^e := Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
    change g/(n:ℝ)^e ≤ 1-mixingRate D (powerExpansionProfile κ δ n) at gap
    have gapPos := (div_pos gp pos).trans_le gap
    rw [show (1/g)*(n:ℝ)^e = (n:ℝ)^e/g by ring]
    exact (div_le_div_iff₀ gapPos gp).mpr (by
      have bound := (div_le_iff₀ pos).mp gap
      simpa only [one_mul,mul_comm] using bound)
  · intro n G np cap profile t late u v
    letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
    have time : C*(Fintype.card (Fin n):ℝ)^e ≤ t := by
      simpa only [Fintype.card_fin] using late
    simpa only [Fintype.card_fin] using mix _ G cap profile t time u v

/-- The power-type isoperimetric corollary in terms of the paper's dimension
and unnormalized edge boundary. -/
theorem exact_even_cycle_window_of_power_isoperimetry
    {D m₀ : ℕ} {κ d η : ℝ} (dp : 0 < D) (kp : 0 < κ) (dim : 4 < d) (ηpos : 0 < η) :
    ∃ C > 0, ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      3 ≤ n → G.Connected → (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) →
      (∀ u, 3 ≤ G.degree u ∧ G.degree u ≤ D) →
      (∀ T : Finset (Fin n), T.Nonempty → 2*T.card ≤ n →
        κ * (T.card:ℝ)^(1-1/d) ≤ (cutEdges G (T : Set (Fin n))).ncard) →
      η*n ≤ ({u | RootOnShortCycle G u m₀} : Set (Fin n)).ncard →
      ∀ P : ℕ, Even P → C*(n:ℝ)^(2/d) ≤ P → (P:ℝ) ≤ c*Real.sqrt n →
      HasCycleLength G P := by
  have positive : 0 < d := by linarith
  have small : 4*(1/d) < 1 := by rw [mul_one_div]; exact (div_lt_one positive).mpr dim
  obtain ⟨C,cp,c,cp',n₀,win⟩ := exact_power_profile_even_cycle_window (m₀ := m₀)
    dp kp (one_div_pos.mpr positive) small ηpos
  refine ⟨C,cp,c,cp',n₀,fun n hn G size conn deleted degrees profile density P even low high ↦ ?_⟩
  have expand : EdgeExpansionProfile G (powerExpansionProfile κ (1/d)) := by
    apply (powerExpansionProfile_iff G).mpr
    simpa only [Fintype.card_fin] using profile
  exact win n hn G ⟨size,conn,deleted,degrees,expand,density⟩ P even
    (by simpa only [mul_one_div] using low) high

/-- The logarithmic profile gives its own shorter lower endpoint. A weaker
power profile is used only for summability of the heat-kernel tails. -/
theorem exact_log_profile_even_cycle_window
    {D m₀ : ℕ} {κ a η : ℝ} (dp : 0 < D) (kp : 0 < κ) (an : 0 ≤ a) (ηpos : 0 < η) :
    ExactProfileEvenCycleWindow D (logExpansionProfile κ a) η m₀
      (fun n ↦ (Real.log (2*(n:ℝ)))^(2*a+1)) := by
  obtain ⟨b,bp,compares⟩ := exists_power_profile_le_log kp an
  let γ := (b/(5 : ℝ)^(1/8 : ℝ))^2/(64*(D:ℝ)^2)
  let envelope (t : ℕ) := (1+(1/4:ℝ)*γ*(t/2 : ℕ))^(-4:ℝ)
  let g := min ((Real.log 2)^(2*a)/4) (κ^2/(32*(D:ℝ)^2))
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gp : 0 < g := lt_min (by positivity) (by positivity)
  have γp : 0 < γ := by dsimp [γ]; positivity
  have summable : Summable (fun t : ℕ ↦ ((t : ℝ)+1)*envelope t) :=
    power_profile_heat_tail_summable (by positivity : 0 < (1/4:ℝ)*γ) (by norm_num : (2:ℝ) < 4)
  have orders : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grows : Tendsto (fun n : ℕ ↦ (Real.log (2*(n:ℝ)))^(2*a+1)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun n ↦ by have := Nat.cast_nonneg (α := ℝ) n; linarith) orders))
  obtain ⟨C,cp,mix⟩ := log_profile_relative_mixing_time kp an dp
  refine exact_profile_even_cycle_window_of_bounds dp ηpos
    (logExpansionProfile_antitone kp.le an) (fun n _ ↦ logExpansionProfile_pos kp n)
    grows (show (0:ℝ) ≤ 10 by norm_num) (fun t ↦ by dsimp [envelope]; positivity) summable
    ?_ (Cgap := 1/(g*Real.log 2)) ?_ cp ?_
  · intro n G np cap profile t u v
    letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
    have weaker : EdgeExpansionProfile G (powerExpansionProfile b (1/8)) := by
      intro T nonempty small
      exact (mul_le_mul_of_nonneg_right (compares T.card) (Nat.cast_nonneg _)).trans
        (profile T nonempty small)
    have estimate := power_profile_heat_bound G bp (δ := 1/8)
      (by norm_num) (by norm_num) dp cap weaker u v t
    norm_num [Fintype.card_fin,γ,envelope] at estimate ⊢
    exact estimate
  · intro n np
    let ℓ := Real.log (2*(n:ℝ))
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
    have leLog : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    have ℓp := log2.trans_le leLog
    have z : 0 < ℓ^(2*a) := Real.rpow_pos_of_pos ℓp _
    have gap : g/ℓ^(2*a) ≤ 1-mixingRate D (logExpansionProfile κ a n) :=
      log_profile_gap_lower kp an dp np
    have gapPos := (div_pos gp z).trans_le gap
    have scale : g ≤ ℓ^(2*a)*(1-mixingRate D (logExpansionProfile κ a n)) := by
      simpa only [mul_comm] using (div_le_iff₀ z).mp gap
    change _ ≤ 1/(g*Real.log 2)*ℓ^(2*a+1)
    calc
      _ ≤ ℓ^(2*a)/g := (div_le_div_iff₀ gapPos gp).mpr (by simpa only [one_mul] using scale)
      _ ≤ _ := by
        rw [Real.rpow_add ℓp,Real.rpow_one]
        apply (le_of_mul_le_mul_right ?_ (mul_pos gp log2))
        calc
          _ = ℓ^(2*a)*Real.log 2 := by field_simp
          _ ≤ ℓ^(2*a)*ℓ := mul_le_mul_of_nonneg_left leLog z.le
          _ = _ := by field_simp
  · intro n G np cap profile t late u v
    letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
    have time : C*(Real.log (2*(Fintype.card (Fin n):ℝ)))^(2*a+1) ≤ t := by
      simpa only [Fintype.card_fin] using late
    simpa only [Fintype.card_fin] using mix _ G cap profile t time u v

/-- The paper's logarithmic expansion and even-cycle conclusion, with the
boundary stated directly for each nonempty small side. -/
theorem exact_even_cycle_window_of_log_isoperimetry
    {D m₀ : ℕ} {κ a η : ℝ} (dp : 0 < D) (kp : 0 < κ) (an : 0 ≤ a) (ηpos : 0 < η) :
    ∃ C > 0, ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      3 ≤ n → G.Connected → (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) →
      (∀ u, 3 ≤ G.degree u ∧ G.degree u ≤ D) →
      (∀ T : Finset (Fin n), T.Nonempty → 2*T.card ≤ n →
        κ*(T.card:ℝ)/(Real.log (2*(T.card:ℝ)))^a ≤ (cutEdges G (T : Set (Fin n))).ncard) →
      η*n ≤ ({u | RootOnShortCycle G u m₀} : Set (Fin n)).ncard →
      ∀ P : ℕ, Even P → C*(Real.log (2*(n:ℝ)))^(2*a+1) ≤ P → (P:ℝ) ≤ c*Real.sqrt n →
      HasCycleLength G P := by
  obtain ⟨C,cp,c,cp',n₀,win⟩ := exact_log_profile_even_cycle_window (m₀ := m₀) dp kp an ηpos
  refine ⟨C,cp,c,cp',n₀,fun n hn G size conn deleted degrees profile density P even low high ↦ ?_⟩
  have expand : EdgeExpansionProfile G (logExpansionProfile κ a) := by
    intro T nonempty small
    rw [logExpansionProfile,max_eq_right (card_pos.mpr nonempty),div_mul_eq_mul_div]
    exact profile T nonempty (by simpa only [Fintype.card_fin] using small)
  exact win n hn G ⟨size,conn,deleted,degrees,expand,density⟩ P even low high

end Erdos64.ExpanderExactCycles
