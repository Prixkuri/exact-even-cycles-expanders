import Erdos64.ExpanderDegreeTwoPeriods
import Erdos64.ExpanderDegreeTimedPacking
import Erdos64.ExpanderMissingPacked

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset Filter Topology
open scoped Classical

structure DegreePackedClosingData {n : ℕ} (G : SimpleGraph (Fin n)) (P B D Q : ℕ) (S : Finset ℕ) where
  L : ℕ
  N : ℕ
  k : ℕ
  a : Fin n
  b : Fin n
  c : Fin n
  sample : ClosingSample (Fin n)
  room : L ≤ N
  margin : P/10+2*L < P/2-7*L
  valid : sample.Valid (halfLazy G) (P/2-7*L) (N-L) L N a b c
  avoids : ¬degreeClosingBad G B D (P/2-7*L) (N-L) L N (fun _ ↦ False) sample
  early : ∀ t ∈ earlyStarts (P/10) L B k,2*L < t+k ∧ t+k+B < P/10
  packed : ∀ zs ∈ [sample.first,sample.second,sample.third],
    HalfPackedStopped G zs (earlyStarts (P/10) L B k) B D k (P/2-7*L) (N-L)
      (repeatedRequests S (Q*(L+1)))

theorem missing_degree_window_has_packed_data {α A h η : ℝ} {m₀ : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (hp : 0 < h) (he : 0 < η)
    (failure : ¬ ExactDegreeEvenCycleWindow α A h η m₀) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S,0 < s) ∧
      ∃ B D : ℕ, ∀ Q cut : ℕ, ∃ (n P : ℕ) (G : SimpleGraph (Fin n)),
        DegreeEligible G α A h η m₀ ∧ Even P ∧ ¬HasCycleLength G P ∧
        ∃ d : DegreePackedClosingData G P B D Q S, cut ≤ d.L := by
  obtain ⟨n,H,P,hyp⟩ := exists_degree_missing_lengths failure
  have np (j) : 0 < n j := by have := (hyp j).1; omega
  letI (j : ℕ) : Nonempty (Fin (n j)) := ⟨⟨0,np j⟩⟩
  have orders : Tendsto n atTop atTop := tendsto_atTop.mpr fun t ↦
    (eventually_ge_atTop t).mono fun j hj ↦ by have := (hyp j).1; omega
  have elig j := (hyp j).2.1
  have mind j := (elig j).2.2.2.1
  have moment j := (elig j).2.2.2.2.1
  have expand j := (elig j).2.2.2.2.2.1
  have low j := (hyp j).2.2.2.1
  have high j := (hyp j).2.2.2.2.1
  let ρ := Real.sqrt (degreeRate h)
  let σ := Real.sqrt ρ
  have bounds := degreeRate_bounds hp
  have rp : 0 < ρ := Real.sqrt_pos.mpr bounds.1
  have rl : ρ < 1 := by
    dsimp [ρ]
    nlinarith [Real.sq_sqrt bounds.1.le,Real.sqrt_nonneg (degreeRate h)]
  have sp : 0 < σ := Real.sqrt_pos.mpr rp
  have sl : σ < 1 := by
    dsimp only [σ]
    nlinarith [Real.sq_sqrt rp.le,Real.sqrt_nonneg ρ]
  obtain ⟨f,S,B,D,ε,mono,ne,gcd,spos,ep,existsSample⟩ :=
    exists_degree_two_period_closing_samples ha hl he hp H orders elig
  obtain ⟨C,cp,density⟩ := exists_density_multiplier ep
  have pp : ∀ᶠ j in atTop,0 < P j := by
    filter_upwards [missing_length_dominates_mix sp sl orders low 0 1] with j hj
    simpa using hj
  let N j := 8*C*P (f j)
  have small := (missing_degree_horizon_small H mind pp high (8*C)).comp mono.tendsto_atTop
  obtain ⟨k,r,_,samples⟩ := existsSample N small
  refine ⟨S,ne,gcd,spos,B,D,fun Q cut ↦ ?_⟩
  let copies := C*(S.card*Q*rootedBallBound D (B+B))
  have geom := missing_length_windows sp sl orders low C cp B k r copies
  have large := (tendsto_natCast_atTop_atTop.comp orders).eventually_ge_atTop A
  obtain ⟨i,⟨⟨⟨hs,hw⟩,hcut⟩,hp'⟩,hlg⟩ := (samples.and (mono.tendsto_atTop.eventually geom) |>.and
    (mono.tendsto_atTop.eventually (closingMixTime_eventually_ge sp sl orders np cut)) |>.and
    (mono.tendsto_atTop.eventually pp) |>.and (mono.tendsto_atTop.eventually large)).exists
  let p := P (f i)
  let L := closingMixTime σ (n (f i))
  let I := earlyStarts (p/10) L B k
  let J := lateStarts (N i) k
  obtain ⟨ei,lj,margin,early,late,fits⟩ := hw
  have room : L ≤ N i := by
    have pN : p ≤ N i := by
      change p ≤ 8*C*p
      simpa using Nat.mul_le_mul_right p (show 1 ≤ 8*C by omega)
    change p/10+2*L < p/2-7*L at margin
    omega
  have big : ∀ R ∈ ({I,J} : Finset (Finset ℕ)),r ≤ R.card := by
    intro R hR
    rcases mem_insert.mp hR with rfl | hJ
    · exact (Nat.le_add_right ..).trans ei
    · obtain rfl := mem_singleton.mp hJ; exact (Nat.le_add_right ..).trans lj
  let G := H (f i)
  letI : DecidableEq (Fin (n (f i))) := instDecidableEqFin _
  have mix : RelativeMixing (degreeMass G) (halfLazy G) L := by
    apply relativeMixing_of_abs
    intro t ht u v
    have le : A ≤ Fintype.card (Fin (n (f i))) := by simpa only [Fintype.card_fin] using hlg
    apply degree_mixes_at_closing_time G ha.le hp (mind (f i)) _ le (expand (f i)) t _ u v
    · simpa only [Fintype.card_fin] using moment (f i)
    · simpa only [Fintype.card_fin] using ht
  obtain ⟨a,b,c,s,valid,good⟩ := hs (p/2-7*L) (N i-L) L {I,J} (by omega)
    mix (by exact (card_insert_le ..).trans_eq (by simp)) big fits
  have margin' : p/10+2*L < p/2-7*L := margin
  have target : p/2-7*L ≤ p := by omega
  let requests := repeatedRequests S (Q*(L+1))
  have budget := repeatedRequests_budget ep density S I J hp' target
    ((Nat.le_add_left ..).trans ei) ((Nat.le_add_left ..).trans lj)
  have packed (zs) (leg : zs ∈ [s.first,s.second,s.third]) :
      HalfPackedStopped G zs I B D k (p/2-7*L) (N i-L) requests := by
    have clear : ¬degreePeriodShortfall G B D k ε S {I,J} zs := by
      intro fail
      apply good
      apply Or.inl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at leg
      rcases leg with rfl | rfl | rfl
      · exact Or.inl fail
      · exact Or.inr (Or.inl fail)
      · exact Or.inr (Or.inr fail)
    have count (u) (hu : u ∈ S) (R) (hr : R ∈ ({I,J} : Finset (Finset ℕ))) :
        ε*R.card/4 ≤ ∑ j ∈ R,eventIndicator (HalfFullArcAtTime G B D u (j+k) zs) :=
      le_of_not_gt (fun h ↦ clear ⟨u,hu,R,hr,h⟩)
    obtain ⟨u,hu⟩ := ne
    apply half_stopped_packing_of_counts G I J zs requests (s := u)
    · intro j hj
      have := (early j hj).2
      omega
    · exact fun j hj ↦ (late j hj).2
    · exact fun u hu ↦ budget.1.trans (count u (repeatedRequests_mem S _ u hu) I (by simp))
    · exact budget.2.trans (count u hu J (by simp))
  refine ⟨_,p,G,elig _,(hyp _).2.2.1,(hyp _).2.2.2.2.2,
    ⟨L,N i,k,a,b,c,s,room,margin,valid,?_,early,packed⟩,hcut⟩
  rintro (impossible | other)
  · simpa [anyWalk] using impossible
  · exact good (Or.inr other)

end Erdos64.ExpanderDegreeMoments
