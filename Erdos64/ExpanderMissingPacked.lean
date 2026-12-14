import Erdos64.ExpanderTimedPacking

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical

/-- Data for the deterministic closing argument. The traces, both
networks, and the retained alternatives refer to a single sample. -/
structure PackedClosingData {n : ℕ} (G : SimpleGraph (Fin n)) (D P B Q : ℕ) (S : Finset ℕ) where
  L : ℕ
  N : ℕ
  k : ℕ
  a : Fin n
  b : Fin n
  c : Fin n
  sample : ClosingSample (Fin n)
  room : L ≤ N
  margin : P/10+2*L < P/2-7*L
  valid : sample.Valid (lazyKernel G D) (P/2-7*L) (N-L) L N a b c
  avoids : ¬closingBad G (P/2-7*L) (N-L) L B N (fun _ ↦ False) sample
  early : ∀ t ∈ earlyStarts (P/10) L B k,2*L < t+k ∧ t+k+B < P/10
  packed : ∀ zs ∈ [sample.first,sample.second,sample.third],
    PackedStopped G zs (earlyStarts (P/10) L B k) B k (P/2-7*L) (N-L) (repeatedRequests S (Q*(L+1)))

theorem closingMixTime_eventually_ge {ρ : ℝ} (rp : 0 < ρ) (rl : ρ < 1)
    {n : ℕ → ℕ} (orders : Tendsto n atTop atTop) (np : ∀ i,0 < n i) (cut : ℕ) :
    ∀ᶠ i in atTop,cut ≤ closingMixTime ρ (n i) := by
  have grows : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp orders
  filter_upwards [grows.eventually_gt_atTop (1/(3*ρ^cut))] with i big
  by_contra! small
  have lower := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le rl.le small.le)
    (Nat.cast_nonneg (n i) : (0:ℝ) ≤ _)
  have upper := closingMixTime_mixes rp rl (np i)
  have := (div_lt_iff₀ (by positivity : 0 < 3*ρ^cut)).mp big
  linarith

/-- In a missing-window sequence the increment set is fixed before the
requested multiplicity and any lower bound on the mixing time are given. -/
theorem missing_window_has_packed_data {D m₀ : ℕ} {h η : ℝ} (hp : 0 < h) (epos : 0 < η)
    (failure : ¬ ExactEvenCycleWindow D h η m₀) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S,0 < s) ∧
      ∃ B : ℕ, ∀ Q cut : ℕ, ∃ (n P : ℕ) (G : SimpleGraph (Fin n)),
        Eligible G D h η m₀ ∧ Even P ∧ ¬HasCycleLength G P ∧
        ∃ d : PackedClosingData G D P B Q S, cut ≤ d.L := by
  classical
  obtain ⟨n,H,P,hyp⟩ := exists_missing_lengths_of_not_window failure
  have np (j) : 0 < n j := by have := (hyp j).1; omega
  letI (j : ℕ) : Nonempty (Fin (n j)) := ⟨⟨0,np j⟩⟩
  have orders : Tendsto n atTop atTop := tendsto_atTop.mpr fun t ↦
    (eventually_ge_atTop t).mono fun j hj ↦ by have := (hyp j).1; omega
  have elig j := (hyp j).2.1
  have low j := (hyp j).2.2.2.1
  have high j := (hyp j).2.2.2.2.1
  have dp : 0 < D := by have := (elig 0).2.2.2.1 (Classical.arbitrary (Fin (n 0))); omega
  obtain ⟨rp,rl⟩ := mixingRate_pos_lt_one dp hp
  obtain ⟨f,S,B,ε,mono,ne,gcd,spos,ep,existsSample⟩ :=
    exists_two_period_closing_samples H hp epos orders elig
  obtain ⟨A,apos,density⟩ := exists_density_multiplier ep
  have pp : ∀ᶠ j in atTop,0 < P j := by
    filter_upwards [missing_length_dominates_mix rp rl orders low 0 1] with j hj
    simpa using hj
  let N j := 8*A*P (f j)
  have small := (missing_length_horizon_small np pp high (8*A)).comp mono.tendsto_atTop
  obtain ⟨k,r,_,samples⟩ := existsSample N small
  refine ⟨S,ne,gcd,spos,B,fun Q cut ↦ ?_⟩
  let copies := A*(S.card*Q*rootedBallBound D (B+B))
  have geom := missing_length_windows rp rl orders low A apos B k r copies
  obtain ⟨i,⟨⟨hs,hw⟩,hcut⟩,hp'⟩ := (samples.and (mono.tendsto_atTop.eventually geom) |>.and
    (mono.tendsto_atTop.eventually (closingMixTime_eventually_ge rp rl orders np cut)) |>.and
    (mono.tendsto_atTop.eventually pp)).exists
  let p := P (f i)
  let L := closingMixTime (mixingRate D h) (n (f i))
  let I := earlyStarts (p/10) L B k
  let J := lateStarts (N i) k
  obtain ⟨ei,lj,margin,early,late,fits⟩ := hw
  have room : L ≤ N i := by
    have pN : p ≤ N i := by
      change p ≤ 8*A*p
      simpa using Nat.mul_le_mul_right p (show 1 ≤ 8*A by omega)
    change p/10+2*L < p/2-7*L at margin
    omega
  have big : ∀ R ∈ ({I,J} : Finset (Finset ℕ)),r ≤ R.card := by
    intro R hR
    rcases mem_insert.mp hR with rfl | hJ
    · exact (Nat.le_add_right ..).trans ei
    · obtain rfl := mem_singleton.mp hJ; exact (Nat.le_add_right ..).trans lj
  obtain ⟨a,b,c,s,valid,good⟩ := hs (p/2-7*L) (N i-L) L {I,J} (by omega)
    (closingMixTime_mixes rp rl (np _)) (by exact (card_insert_le ..).trans_eq (by simp)) big fits
  have cap (u) : (H (f i)).degree u ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact ((elig (f i)).2.2.2.1 u).2
  have packed := closingSample_packed (H (f i)) (P := p) (Q := Q) S I J ne ep density cap s good
    hp' (by omega) (fun t ht ↦ ((early t ht).2.le.trans ((Nat.le_add_right ..).trans margin.le))) (fun t ht ↦ (late t ht).2)
    ((Nat.le_add_left ..).trans ei) ((Nat.le_add_left ..).trans lj)
  refine ⟨_,p,H (f i),elig _,(hyp _).2.2.1,(hyp _).2.2.2.2.2,
    ⟨L,N i,k,a,b,c,s,room,margin,valid,?_,early,packed⟩,hcut⟩
  rintro (impossible | other)
  · simpa [anyWalk] using impossible
  · exact good (Or.inr other)

end Erdos64.ExpanderExactCycles
