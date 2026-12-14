import Erdos64.ExpanderClosingUnion

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical

/-- A fixed truncation radius suffices for both periods. Once it has
been chosen, a fixed lower bound on both cardinalities controls the
variance terms uniformly in the positions of the periods. -/
theorem two_period_error_small {ρ ε : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1) (ep : 0 < ε)
    (B c : ℕ) (cp : 0 < c) {N n : ℕ → ℕ}
    (small : Tendsto (fun i ↦ ((N i+1 : ℕ) : ℝ)^2/n i) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃ r : ℕ, 0 < r ∧ ∀ᶠ i in atTop,
      ∀ periods : Finset (Finset ℕ), periods.card ≤ 2 → (∀ I ∈ periods,r ≤ I.card) →
      (c : ℝ)*∑ I ∈ periods,
        (8*(((k+(B+k) : ℕ) : ℝ)+1/(1-ρ))/(ε^2*I.card) +
        4*lateError ρ B (N i+1) (n i) k/ε) ≤ 1/6 := by
  have cpos : 0 < (c:ℝ) := by exact_mod_cast cp
  let δ := 1/(24*(c:ℝ))
  have dp : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_lateError_lt hn hlt B (show 0 < δ*ε/4 by positivity) small] with k hk
  let W := 8*(((k+(B+k) : ℕ) : ℝ)+1/(1-ρ))
  obtain ⟨r,hr⟩ := exists_nat_gt (W/(ε^2*δ))
  refine ⟨r+1,by omega,?_⟩
  filter_upwards [hk] with i hi
  intro periods two big
  have single (I) (hI : I ∈ periods) :
      W/(ε^2*I.card)+4*lateError ρ B (N i+1) (n i) k/ε ≤ 2*δ := by
    have enough := big I hI
    have ip : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (by omega)
    have bound : (r:ℝ) ≤ I.card := by exact_mod_cast (show r ≤ I.card by omega)
    have var := (div_lt_iff₀ (by positivity : 0 < ε^2*δ)).mp (hr.trans_le bound)
    have v : W/(ε^2*I.card) ≤ δ := (div_le_iff₀ (by positivity)).2 (by linarith)
    have e : 4*lateError ρ B (N i+1) (n i) k/ε ≤ δ := (div_le_iff₀ ep).2 (by linarith)
    linarith
  apply (mul_le_mul_of_nonneg_left (sum_le_sum single) cpos.le).trans
  simp only [sum_const,nsmul_eq_mul]
  have two' : (periods.card:ℝ) ≤ 2 := by exact_mod_cast two
  calc
    _ ≤ (c:ℝ)*(2*(2*δ)) := by gcongr
    _ = _ := by dsimp [δ]; field_simp; ring

/-- With a graph-dependent gap the minimum period size grows like its inverse.
The cutoff selecting the local events stays fixed along the subsequence. -/
theorem two_period_envelope_error_small {ρ envelope : ℕ → ℝ}
    {ε c₀ : ℝ} (ep : 0 < ε) (cn : 0 ≤ c₀)
    (B c : ℕ) (cp : 0 < c) {N n : ℕ → ℕ}
    (small : Tendsto (fun i ↦ ((N i : ℝ)+1)^2/n i) atTop (𝓝 0)) :
    ∀ᶠ k in atTop,
      let r (i : ℕ) := ⌈(8*(((k+(B+k) : ℕ) : ℝ)+1/(1-ρ i))) /
        (ε^2*(1/(24*(c:ℝ))))⌉₊ + 1
      ∀ᶠ i in atTop,
        ∀ periods : Finset (Finset ℕ), periods.card ≤ 2 → (∀ I ∈ periods,r i ≤ I.card) →
        (c : ℝ)*∑ I ∈ periods,
          (8*(((k+(B+k) : ℕ) : ℝ)+1/(1-ρ i))/(ε^2*I.card) +
          4*arcEnvelopeError envelope (c₀/n i) B (N i) k/ε) ≤ 1/6 := by
  have cpos : 0 < (c:ℝ) := by exact_mod_cast cp
  let δ := 1/(24*(c:ℝ))
  have dp : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_arcEnvelopeError_lt (envelope := envelope) B
    (show 0 < δ*ε/4 by positivity) cn small] with k hk
  let W (i : ℕ) := 8*(((k+(B+k) : ℕ) : ℝ)+1/(1-ρ i))
  filter_upwards [hk] with i hi
  intro periods two big
  have single (I) (hI : I ∈ periods) :
      W i/(ε^2*I.card)+4*arcEnvelopeError envelope (c₀/n i) B (N i) k/ε ≤ 2*δ := by
    have enough := big I hI
    change ⌈W i/(ε^2*δ)⌉₊+1 ≤ I.card at enough
    have ip : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (by omega)
    have bound : (⌈W i/(ε^2*δ)⌉₊ : ℝ) ≤ I.card := by exact_mod_cast (show ⌈W i/(ε^2*δ)⌉₊ ≤ I.card by omega)
    have var := (div_le_iff₀ (by positivity : 0 < ε^2*δ)).mp ((Nat.le_ceil _).trans bound)
    have v : W i/(ε^2*I.card) ≤ δ := (div_le_iff₀ (by positivity)).2 (by linarith)
    have e : 4*arcEnvelopeError envelope (c₀/n i) B (N i) k/ε ≤ δ :=
      (div_le_iff₀ ep).2 (by linarith)
    linarith
  apply (mul_le_mul_of_nonneg_left (sum_le_sum single) cpos.le).trans
  simp only [sum_const,nsmul_eq_mul]
  have two' : (periods.card:ℝ) ≤ 2 := by exact_mod_cast two
  calc
    _ ≤ (c:ℝ)*(2*(2*δ)) := by gcongr
    _ = _ := by dsimp [δ]; field_simp; ring

def periodShortfall {V : Type*} (G : SimpleGraph V) (B k : ℕ) (ε : ℝ)
    (S : Finset ℕ) (periods : Finset (Finset ℕ)) (zs : List V) :=
  ∃ s ∈ S,∃ I ∈ periods,(∑ j ∈ I,eventIndicator (FullArcAtTime G B s (j+k) zs)) < ε*I.card/4

open private lazyKernel_nonneg from Erdos64.ExpanderMixing

theorem exists_two_period_closing_samples {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hp : 0 < h) (epos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S,0 < s) ∧ 0 < ε ∧
      ∀ N : ℕ → ℕ, Tendsto (fun i ↦ ((N i+1 : ℕ) : ℝ)^2/n (f i)) atTop (𝓝 0) →
      ∃ k r : ℕ, 0 < r ∧ ∀ᶠ i in atTop,
        ∀ m T L (periods : Finset (Finset ℕ)), T+L ≤ N i → (n (f i) : ℝ)*mixingRate D h^L ≤ 1/3 →
        periods.card ≤ 2 → (∀ I ∈ periods,r ≤ I.card) → (∀ I ∈ periods,∀ j ∈ I,j+(k+(B+k)) ≤ N i) →
        ∃ a b c s,s.Valid (lazyKernel (H (f i)) D) m T L (N i) a b c ∧
          ¬closingBad (H (f i)) m T L B (N i) (periodShortfall (H (f i)) B k ε S periods) s := by
  classical
  obtain ⟨f,S,B,ε,mono,ne,gcd,spos,ep,bound⟩ := exists_joint_full_arc_bound H hp epos orders eligible
  refine ⟨f,S,B,ε,mono,ne,gcd,spos,ep,fun N small ↦ ?_⟩
  have dp : 0 < D := by have := (eligible 0).2.2.2.1 (Classical.arbitrary (Fin (n 0))); omega
  obtain ⟨rp,rl⟩ := mixingRate_pos_lt_one dp hp
  obtain ⟨k,r,rp',est⟩ := (two_period_error_small rp.le rl ep B S.card ne.card_pos small).exists
  let C := 7*(rootedBallBound D (2*B) : ℝ)+48*rootedBallBound D B+43
  have vanish := small.const_mul C
  simp only [mul_zero] at vanish
  refine ⟨k,r,rp',?_⟩
  filter_upwards [est,bound k,(tendsto_order.mp vanish).2 (1/2) (by norm_num)] with i hi hb hc
  intro m T L periods room mixed two big fits
  let G := H (f i)
  let K := lazyKernel G D
  have cap (u) : G.degree u ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact ((eligible (f i)).2.2.2.1 u).2
  have np : 0 < n (f i) := by simpa using (Fintype.card_pos (α := Fin (n (f i))))
  have np' : 0 < (n (f i) : ℝ) := by exact_mod_cast np
  have mix (j) (hj : L ≤ j) (u v) : |(Fintype.card (Fin (n (f i))) : ℝ)*(K^j) u v-1| ≤ 1/3 := by
    rw [Fintype.card_fin,show (n (f i) : ℝ)*(K^j) u v-1 =
      (n (f i) : ℝ)*((K^j) u v-1/n (f i)) by field_simp,abs_mul,abs_of_pos np']
    apply le_trans (mul_le_mul_of_nonneg_left ((eligible (f i)).pointwise_mixing hp j u v) np'.le)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le rl.le hj) np'.le).trans mixed
  have pos (u v) : 0 < (K^(2*L)) u v := by
    have lo := (abs_le.mp (mix (2*L) (by omega) u v)).1
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card (Fin (n (f i)))) : (0:ℝ) ≤ _) h]
  apply exists_valid_of_stationaryClosingMean_lt K (lazyKernel_nonneg G dp cap) (lazyKernel_row G D) _ _
    <;> try exact pos
  apply (closingBad_mass_le K (lazyKernel_symm G D) (lazyKernel_nonneg G dp cap) (lazyKernel_row G D)
    G cap m T L B (N i) room mix _).trans_lt
  have prob := (hb (N i) periods (fun I hI ↦ card_pos.mp (rp'.trans_le (big I hI))) fits).trans
    (hi periods two big)
  change stationaryTraceMean K (N i) (fun zs ↦ eventIndicator (periodShortfall G B k ε S periods zs)) ≤ 1/6 at prob
  rw [Fintype.card_fin]
  have cost := closingCollisionCost_le D B L (N i) (n (f i)) (by omega) np
  have costSmall : closingCollisionCost D B L (N i) (n (f i)) < 1/2 := cost.trans_lt (by
    simpa [C] using hc)
  linarith

/-- Two periods of sufficient size and a prescribed relatively mixed bridge
give a successful sample, under a uniform summable heat envelope. -/
theorem exists_two_period_closing_samples_of_dense_ports
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D : ℕ} (dp : 0 < D)
    (degree : ∀ i u, (H i).degree u ≤ D) {h : ℕ → ℝ} (hp : ∀ i, 0 < h i)
    (expands : ∀ i (T : Finset (Fin (n i))), 2*T.card ≤ n i →
      h i*(T.card:ℝ) ≤ (cutEdges (H i) (T:Set _)).ncard)
    {envelope : ℕ → ℝ} (nn : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t:ℝ)+1)*envelope t))
    {c₀ : ℝ} (cn : 0 ≤ c₀)
    (heat : ∀ i t u v, (lazyKernel (H i) D ^ t) u v ≤ c₀/n i + envelope t)
    (f : ℕ → ℕ) {S : Finset ℕ} (ne : S.Nonempty) (B : ℕ) {δ : ℝ} (pos : 0 < δ)
    (dense : ∀ k, ∀ᶠ i in atTop,
      ∀ s ∈ S, δ*n (f i) ≤ ((univ.filter (fun u ↦ FinitePortAt (H (f i)) u D B s k)).card : ℝ)) :
    ∃ ε > 0, ∀ N : ℕ → ℕ, Tendsto (fun i ↦ ((N i:ℝ)+1)^2/n (f i)) atTop (𝓝 0) →
      ∃ (k : ℕ) (r : ℕ → ℕ), (∀ i, 0 < r i) ∧
        (∃ C > 0, ∀ i,(r i : ℝ) ≤ C*(1+1/(1-mixingRate D (h (f i))))) ∧
        ∀ᶠ i in atTop,
          ∀ m T L (periods : Finset (Finset ℕ)), T+L ≤ N i →
          (∀ j ≥ L, ∀ u v, |(n (f i):ℝ)*(lazyKernel (H (f i)) D ^ j) u v-1| ≤ 1/3) →
          periods.card ≤ 2 → (∀ I ∈ periods,r i ≤ I.card) →
          (∀ I ∈ periods,∀ j ∈ I,j+(k+(B+k)) ≤ N i) →
          ∃ a b c s,s.Valid (lazyKernel (H (f i)) D) m T L (N i) a b c ∧
            ¬closingBad (H (f i)) m T L B (N i) (periodShortfall (H (f i)) B k ε S periods) s := by
  classical
  obtain ⟨ε,ep,bound⟩ := joint_full_arc_bound_of_dense_ports H dp degree hp expands nn summable
    (fun i ↦ div_nonneg cn (Nat.cast_nonneg (n i))) heat f S B pos dense
  refine ⟨ε,ep,fun N small ↦ ?_⟩
  let gap (i : ℕ) := mixingRate D (h (f i))
  obtain ⟨k,est⟩ := (two_period_envelope_error_small (ρ := gap) (envelope := envelope)
    ep cn B S.card ne.card_pos small).exists
  let w := k+(B+k)
  let x := ε^2*(1/(24*(S.card:ℝ)))
  let r (i : ℕ) := ⌈8*((w:ℝ)+1/(1-gap i))/x⌉₊+1
  have xp : 0 < x := by
    have : (0:ℝ) < S.card := Nat.cast_pos.mpr ne.card_pos
    dsimp [x]; positivity
  have rp (i : ℕ) : 0 < r i := by dsimp [r]; omega
  have grow : ∃ C > 0, ∀ i, (r i:ℝ) ≤ C*(1+1/(1-gap i)) := by
    refine ⟨8*((w:ℝ)+1)/x+2, by positivity, fun i ↦ ?_⟩
    have gi := (mixingRate_pos_lt_one dp (hp (f i))).2
    have zi : 0 ≤ (1:ℝ)/(1-gap i) := div_nonneg (by norm_num) (sub_nonneg.mpr gi.le)
    have atMost := (Nat.ceil_lt_add_one (show 0 ≤ 8*((w:ℝ)+1/(1-gap i))/x by positivity)).le
    dsimp [r]
    rw [Nat.cast_add,Nat.cast_one]
    apply (add_le_add_right atMost 1).trans
    have wy := mul_nonneg (Nat.cast_nonneg w) zi
    have scale : 8*((w:ℝ)+1/(1-gap i)) ≤ 8*((w:ℝ)+1)*(1+1/(1-gap i)) := by
      nlinarith only [wy]
    calc
      _ ≤ 8*((w:ℝ)+1)*(1+1/(1-gap i))/x + 1+1 :=
        add_le_add_right (add_le_add_right (div_le_div_of_nonneg_right scale xp.le) 1) 1
      _ = (8*((w:ℝ)+1)/x)*(1+1/(1-gap i))+2 := by ring
      _ ≤ (8*((w:ℝ)+1)/x+2)*(1+1/(1-gap i)) := by
        rw [add_mul]
        exact add_le_add_left (by linarith) _
  let C := 7*(rootedBallBound D (2*B) : ℝ)+48*rootedBallBound D B+43
  have vanish := small.const_mul C
  simp only [mul_zero] at vanish
  refine ⟨k,r,rp,grow,?_⟩
  filter_upwards [est,bound k,vanish.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hb hc
  intro m T L periods room mixed two big fits
  let G := H (f i)
  let K := lazyKernel G D
  have cap := degree (f i)
  have np : 0 < n (f i) := Fin.pos (Classical.arbitrary (Fin (n (f i))))
  have mix (j) (hj : L ≤ j) (u v) :
      |(Fintype.card (Fin (n (f i))) : ℝ)*(K^j) u v-1| ≤ 1/3 := by
    simpa only [Fintype.card_fin] using mixed j hj u v
  have positive (u v) : 0 < (K^(2*L)) u v := by
    have lo := (abs_le.mp (mix (2*L) (by omega) u v)).1
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card (Fin (n (f i)))) : (0:ℝ) ≤ _) h]
  apply exists_valid_of_stationaryClosingMean_lt K (lazyKernel_nonneg G dp cap) (lazyKernel_row G D) _ _
    <;> try exact positive
  apply (closingBad_mass_le K (lazyKernel_symm G D) (lazyKernel_nonneg G dp cap) (lazyKernel_row G D)
    G cap m T L B (N i) room mix _).trans_lt
  have prob := (hb (N i) periods (fun I hI ↦ card_pos.mp ((rp i).trans_le (big I hI))) fits).trans
    (hi periods two big)
  change stationaryTraceMean K (N i) (fun zs ↦ eventIndicator (periodShortfall G B k ε S periods zs)) ≤ 1/6 at prob
  rw [Fintype.card_fin]
  have cost := closingCollisionCost_le D B L (N i) (n (f i)) (by omega) np
  have costSmall : closingCollisionCost D B L (N i) (n (f i)) < 1/2 := cost.trans_lt (by
    simpa [C,Nat.cast_add,Nat.cast_one] using hc)
  linarith

/-- Indices here are window starts: the successful short arc starts at
j+k. The early upper endpoint leaves the whole arc strictly before T. -/
def earlyStarts (T L B k : ℕ) := Icc (2*L+1) (T-(B+k+1))
def lateStarts (N k : ℕ) := Icc (N/2) (3*N/4-k)

theorem two_period_geometry {T L B k N r : ℕ}
    (earlySize : 2*L+1+r+(B+k+1) ≤ T) (earlyEnd : T+k ≤ N)
    (lateSize : N/2+r+k ≤ 3*N/4) (lateEnd : 3*N/4+B+k ≤ N) :
    let I := earlyStarts T L B k
    let J := lateStarts N k
    r ≤ I.card ∧ r ≤ J.card ∧
    (∀ j ∈ I,2*L < j+k ∧ j+k+B < T) ∧
    (∀ j ∈ J,N/2 ≤ j+k ∧ j+k ≤ 3*N/4) ∧
    (∀ A ∈ ({I,J} : Finset (Finset ℕ)),∀ j ∈ A,j+(k+(B+k)) ≤ N) := by
  dsimp only
  have early (j) (hj : j ∈ earlyStarts T L B k) : 2*L < j+k ∧ j+k+B < T := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    omega
  have late (j) (hj : j ∈ lateStarts N k) : N/2 ≤ j+k ∧ j+k ≤ 3*N/4 := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    omega
  refine ⟨?_,?_,early,late,?_⟩
  · rw [earlyStarts,Nat.card_Icc]; omega
  · rw [lateStarts,Nat.card_Icc]; omega
  · intro A hA j hj
    rcases mem_insert.mp hA with rfl | mem
    · have := (early j hj).2; omega
    · obtain rfl := mem_singleton.mp mem
      have := (late j hj).2; omega

end Erdos64.ExpanderExactCycles
