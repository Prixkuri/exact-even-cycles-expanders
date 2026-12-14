import Erdos64.FixedGirthExclusionBudget

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph

/-- At large order the explicit double logarithm in the short-cycle
theorem has the cutoff required by the network, with one absolute factor. -/
theorem short_cutoff_le (b n : ℕ) (size : 15*(b+1) ≤ n) :
    ⌈200000 * Real.logb 2 (Real.logb 2 (15*(((b+1)*n : ℕ):ℝ)))⌉₊ ≤
      200000*⌈1+Real.logb 2 (scale n)⌉₊ := by
  have large : 15*((b:ℝ)+1) ≤ n := by exact_mod_cast size
  have npos : 0 < (n:ℝ) := by linarith [show (0:ℝ) ≤ b by positivity]
  have prod : 15*(((b+1)*n : ℕ):ℝ) ≤ (2*(n:ℝ))^2 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right large npos.le,sq_nonneg (n:ℝ)]
  have first := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by push_cast; positivity) prod
  rw [Real.logb_pow] at first
  have positive : 1 < 15*(((b+1)*n : ℕ):ℝ) := by exact_mod_cast (by nlinarith : 1 < 15*((b+1)*n))
  have next := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Real.logb_pos (by norm_num) positive) first
  change Real.logb 2 _ ≤ Real.logb 2 (2*scale n) at next
  have sp : 0 < scale n := Real.logb_pos (by norm_num) (by linarith)
  rw [Real.logb_mul (by norm_num) sp.ne',Real.logb_self_eq_one (by norm_num)] at next
  apply Nat.ceil_le.mpr
  push_cast
  push_cast at next
  exact mul_le_mul_of_nonneg_left (next.trans (Nat.le_ceil _)) (by norm_num)

set_option exponentiation.threshold 512 in
/-- Both density regimes with a fixed surplus margin survive the
entire exclusion budget. This statement is uniform over deletion sets. -/
private theorem deletion_bound_at_order (b M : ℕ) (hb : 0 < b) (threshold : 2^(2^(400:ℕ)) ≤ M) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let s := scale n
    n₀ ≤ n → (∀ x, G.degree x ≤ b) → ¬ HasPowerCycle G →
    (2202*n ≤ 1000*G.edgeFinset.card ∨ (b ≤ 3 ∧ 1492*n ≤ 1000*G.edgeFinset.card)) →
    ∀ X : Finset V, X.card ≤ ⌊Real.exp ((Real.logb 2 s)^8)⌋₊ →
      ∃ t ≤ 200000*⌈1+Real.logb 2 s⌉₊,
        HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t := by
  obtain ⟨n₁,absorb⟩ := Filter.eventually_atTop.1 (eventual_deletion_budget 1 (1000*b)
    (by norm_num) (by positivity))
  refine ⟨max n₁ (max (2*b*M) (1000+15*(b+1))),?_⟩
  intro V _ decV G _ n s large cap avoid dense X small
  have eqDec : decV = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst decV
  classical
  let budget := ⌊Real.exp ((Real.logb 2 s)^8)⌋₊
  have sized := (le_max_right ..).trans large
  have mlarge := (le_max_left ..).trans sized
  have nbig := (le_max_right ..).trans sized
  have absorb' := absorb n ((le_max_left ..).trans large)
  have loss : 1000*(b*budget) ≤ n := by
    have est := Nat.floor_le (Real.exp_pos ((Real.logb 2 s)^8)).le
    have mul := mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ 1000*(b:ℝ))
    change (1000*(b:ℝ))*Real.exp (1*(Real.logb 2 s)^8) ≤ n at absorb'
    rw [one_mul] at absorb'
    exact_mod_cast (by simpa [budget,mul_assoc] using mul.trans absorb' :
      (1000:ℝ)*(b*budget) ≤ n)
  have get (k : ℕ) (pos : 0 < k) (room : n+k+b*budget ≤ G.edgeFinset.card)
      (regime : 6*n ≤ 5*k ∨ (b ≤ 3 ∧ 49*n ≤ 100*k)) (big : b*M ≤ 2*k) :
      ∃ t ≤ 200000*⌈1+Real.logb 2 s⌉₊, HasCycleLength
        (G.induce ((Finset.univ \ X : Finset V) : Set V)) t := by
    obtain ⟨t,ht,cycle⟩ := short_cycle_after_small_deletion G b k budget M pos hb cap avoid room
      regime threshold big X small
    clear threshold
    exact ⟨t,ht.trans (short_cutoff_le b n (by omega)),cycle⟩
  clear threshold
  rcases dense with high|⟨sub,low⟩
  · exact get ((6*n+4)/5) (by omega) (by omega) (Or.inl (by omega)) (by
      rw [show 2*b*M = 2*(b*M) by ring] at mlarge; omega)
  · exact get ((49*n+99)/100) (by omega) (by omega) (Or.inr ⟨sub,by omega⟩) (by
      rw [show 2*b*M = 2*(b*M) by ring] at mlarge; omega)

theorem eventual_short_cycles_after_deletion (b : ℕ) (hb : 0 < b) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let s := scale n
    n₀ ≤ n → (∀ x, G.degree x ≤ b) → ¬ HasPowerCycle G →
    (2202*n ≤ 1000*G.edgeFinset.card ∨ (b ≤ 3 ∧ 1492*n ≤ 1000*G.edgeFinset.card)) →
    ∀ X : Finset V, X.card ≤ ⌊Real.exp ((Real.logb 2 s)^8)⌋₊ →
      ∃ t ≤ 200000*⌈1+Real.logb 2 s⌉₊,
        HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t :=
  deletion_bound_at_order b _ hb le_rfl

end Erdos64.FixedOrdinaryGirth
