import Erdos64.FixedOrdinaryGirth

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph

/-- Distribute an integer demand among independent bounded counters. -/
theorem allocate {I : Type*} [DecidableEq I] (cap : I → ℕ) (s : Finset I) (q : ℕ)
    (bound : q ≤ ∑ i ∈ s, cap i) : ∃ f : I → ℕ, (∀ i, f i ≤ cap i) ∧ ∑ i ∈ s, f i = q := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    simp at bound
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [bound]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at bound
    obtain ⟨f,limit,total⟩ := ih (q - min q (cap i)) (by omega)
    refine ⟨Function.update f i (min q (cap i)),?_,?_⟩
    · intro j
      by_cases eq : j = i
      · subst j; simp
      · simpa [Function.update_of_ne eq] using limit j
    · have same : ∑ j ∈ s, Function.update f i (min q (cap i)) j = ∑ j ∈ s, f j :=
        Finset.sum_congr rfl (fun j hj => Function.update_of_ne (fun (eq : j = i) => hi (eq ▸ hj)) ..)
      rw [Finset.sum_insert hi,Function.update_self,same,total]
      omega

/-- The eight alternating low/high Ramsey centers contribute eight copies
of one pair residue and four copies of each of the two extremal turn residues. -/
theorem eight_chain_residue (chain low high : ℕ) (d f h : ℕ)
    (pair : Fin 8 → ℕ) (lo hi : Fin 4 → ℕ)
    (lengths : chain = ∑ i, pair i) (left : low = ∑ i, lo i) (right : high = ∑ i, hi i)
    (pd : ∀ i, pair i % 4 = d % 4) (lf : ∀ i, lo i % 4 = f % 4)
    (rh : ∀ i, hi i % 4 = h % 4) : 4 ∣ chain + low + high := by
  have residue {I : Type} [Fintype I] (v : I → ℕ) (r : ℕ) (each : ∀ i, v i % 4 = r % 4) :
      (∑ i, v i) ≡ Fintype.card I * r [MOD 4] := by
    classical
    suffices h : ∀ s : Finset I, (∑ i ∈ s, v i) ≡ s.card * r [MOD 4] by simpa using h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | insert i s fresh ih =>
      simpa [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,Nat.add_mul,Nat.add_comm]
        using Nat.ModEq.add (show v i ≡ r [MOD 4] from each i) ih
  have congruence := ((residue pair d pd).add (residue lo f lf)).add (residue hi h rh)
  simp only [Fintype.card_fin,← lengths,← left,← right,Nat.ModEq] at congruence
  omega
/-- Section 4.5, part VI. Independent arc alternatives realize every fourth
length in the claimed interval, including the target power of two. -/
theorem power_cycle_of_eight_adjustable_chains {V : Type*} (G : SimpleGraph V)
    (base k : ℕ) (one two four : Fin 8 → ℕ) (hk : 2 ≤ k) (aligned : 4 ∣ base)
    (lower : base ≤ 2^k)
    (upper : 2^k ≤ base + 4 * ∑ i, (one i / 4 + two i / 2 + four i))
    (realize : ∀ a b c : Fin 8 → ℕ, (∀ i, a i ≤ one i ∧ b i ≤ two i ∧ c i ≤ four i) →
      HasCycleLength G (base + ∑ i, (a i + 2*b i + 4*c i))) : HasPowerCycle G := by
  have pow : 4 ∣ 2^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨2^j, by rw [pow_add]; rfl⟩
  let q := (2^k - base) / 4
  have exactLen : base + 4*q = 2^k := by dsimp [q]; omega
  let cap i := one i / 4 + two i / 2 + four i
  obtain ⟨f,hf,fsum⟩ := allocate cap Finset.univ q (by change q ≤ ∑ i, (one i / 4 + two i / 2 + four i); omega)
  let x i := min (f i) (one i / 4)
  let y i := min (f i - x i) (two i / 2)
  let z i := f i - x i - y i
  have bounds (i) : 4*x i ≤ one i ∧ 2*y i ≤ two i ∧ z i ≤ four i := by
    have h := hf i
    dsimp [cap] at h
    dsimp [z,y,x]
    omega
  have hlen (i) : 4*x i + 2*(2*y i) + 4*z i = 4*f i := by dsimp [z,y,x]; omega
  have cycle := realize (fun i => 4*x i) (fun i => 2*y i) z bounds
  simp_rw [hlen] at cycle
  rw [← Finset.mul_sum,fsum,exactLen] at cycle
  exact ⟨k,hk,cycle⟩

end Erdos64.FixedOrdinaryGirth
