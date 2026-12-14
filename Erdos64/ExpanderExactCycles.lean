import Erdos64.GraphRouting
import Erdos64.ShortTheta
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.NumberTheory.FrobeniusNumber

namespace Erdos64.ExpanderExactCycles

open SimpleGraph HighEvenGirth

variable {V : Type*} {G : SimpleGraph V}

/-- One piece of a cycle can be replaced by a longer route in the same
carrier, using the same permitted endpoints. The base route is the
zero-increment option of `piece`. -/
structure CycleSwitch (G : SimpleGraph V) where
  piece : RoutePiece G
  increment : ℕ
  alternative : ∃ vs : List V, piece.Fits vs ∧ vs.length = piece.lo + increment

private theorem choose_routes (ps : List (CycleSwitch G)) (us : List ℕ)
    (select : us.Sublist (ps.map CycleSwitch.increment)) :
    ∃ rs : List (List V), List.Forall₂ RoutePiece.Fits (ps.map CycleSwitch.piece) rs ∧
      rs.flatten.length = (ps.map fun p ↦ p.piece.lo).sum + us.sum := by
  induction ps generalizing us with
  | nil =>
    have eq : us = [] := List.sublist_nil.mp select
    subst us
    exact ⟨[], .nil, rfl⟩
  | cons p ps ih =>
    simp only [List.map_cons] at select
    cases select with
    | cons _ rest =>
      obtain ⟨routes, fits, total⟩ := ih _ rest
      obtain ⟨vs, nonempty, simple, chain, inside, entry, exit, len⟩ :=
        p.piece.options 0 (Nat.zero_le _)
      refine ⟨vs :: routes, .cons ⟨nonempty, simple, chain, inside, entry, exit⟩ fits, ?_⟩
      simp only [List.flatten_cons, List.length_append, len, total, List.map_cons, List.sum_cons]
      omega
    | cons₂ _ rest =>
      obtain ⟨routes, fits, total⟩ := ih _ rest
      obtain ⟨vs, fit, len⟩ := p.alternative
      refine ⟨vs :: routes, .cons fit fits, ?_⟩
      simp only [List.flatten_cons, List.length_append, len, total, List.map_cons, List.sum_cons]
      omega

/-- A multiset of increments within the available multiplicities gives a
simple cycle of exactly the base length plus their sum. -/
theorem cycle_length_of_switches (ps : List (CycleSwitch G)) (us : List ℕ)
    (separate : (ps.map CycleSwitch.piece).Pairwise fun a b ↦ Disjoint a.carrier b.carrier)
    (joined : (ps.map CycleSwitch.piece).IsChain RoutePiece.Joins)
    (wrap : ∀ p ∈ (ps.map CycleSwitch.piece).getLast?,
      ∀ q ∈ (ps.map CycleSwitch.piece).head?, p.Joins q)
    (available : ∀ s, us.count s ≤ (ps.map CycleSwitch.increment).count s)
    (large : 3 ≤ (ps.map fun p ↦ p.piece.lo).sum + us.sum) :
    HasCycleLength G ((ps.map fun p ↦ p.piece.lo).sum + us.sum) := by
  obtain ⟨selected, perm, sub⟩ := List.subperm_iff_count.mpr available
  obtain ⟨routes, fits, len⟩ := choose_routes ps selected sub
  rw [perm.sum_eq] at len
  obtain ⟨a, cycle, simple, _, length⟩ :=
    cycle_of_fitting_routes fits separate joined wrap (len.symm ▸ large)
  exact ⟨a, cycle, simple, length.trans len⟩

private theorem list_of_mem_closure {S : Set ℕ} {q : ℕ} (mem : q ∈ AddSubmonoid.closure S) :
    ∃ us : List ℕ, (∀ s ∈ us, s ∈ S) ∧ us.sum = q := by
  induction mem using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨[x], by simpa, by simp⟩
  | zero => exact ⟨[], by simp, rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨xs, mx, hx⟩ := ihx
    obtain ⟨ys, my, hy⟩ := ihy
    exact ⟨xs ++ ys, fun s hs ↦ (List.mem_append.mp hs).elim (mx s) (my s), by simp [hx, hy]⟩

private theorem length_le_sum {S : Set ℕ} (positive : ∀ s ∈ S, 0 < s)
    {us : List ℕ} (mem : ∀ s ∈ us, s ∈ S) : us.length ≤ us.sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h₁ := positive u (mem u (by simp))
    have h₂ := ih (fun s hs ↦ mem s (List.mem_cons_of_mem _ hs))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Sufficiently large multiples of the gcd of positive increments admit a
representation that uses at most the target increment many switches in total. -/
theorem exists_increment_threshold (S : Set ℕ) (positive : ∀ s ∈ S, 0 < s) :
    ∃ N : ℕ, ∀ q ≥ N, Nat.setGcd S ∣ q →
      ∃ us : List ℕ, (∀ s ∈ us, s ∈ S) ∧ us.sum = q ∧ us.length ≤ q := by
  obtain ⟨N, hit⟩ := Nat.exists_mem_closure_of_ge (s := S)
  refine ⟨N, fun q large dvd ↦ ?_⟩
  obtain ⟨us, mem, total⟩ := list_of_mem_closure (hit q large dvd)
  exact ⟨us, mem, total, total ▸ length_le_sum positive mem⟩

/-- The deterministic closing step of the expander argument. Once an even
base cycle and enough disjoint switches of each positive increment are
available, every even target with an admissible deficit is realized exactly. -/
theorem exact_even_cycle_of_switches (S : Set ℕ) (positive : ∀ s ∈ S, 0 < s)
    (gcd : Nat.setGcd S = 1 ∨ Nat.setGcd S = 2) :
    ∃ N : ℕ, ∀ (ps : List (CycleSwitch G)) (P : ℕ),
      let base := (ps.map fun p ↦ p.piece.lo).sum
      (ps.map CycleSwitch.piece).Pairwise (fun a b ↦ Disjoint a.carrier b.carrier) →
      (ps.map CycleSwitch.piece).IsChain RoutePiece.Joins →
      (∀ p ∈ (ps.map CycleSwitch.piece).getLast?,
        ∀ q ∈ (ps.map CycleSwitch.piece).head?, p.Joins q) →
      Even base → Even P → 3 ≤ P → base + N ≤ P →
      (∀ s ∈ S, P - base ≤ (ps.map CycleSwitch.increment).count s) →
      HasCycleLength G P := by
  obtain ⟨N, hit⟩ := exists_increment_threshold S positive
  refine ⟨N, ?_⟩
  intro ps P base separate joined wrap evenBase evenP large above enough
  let q := P - base
  have exactLength : base + q = P := by dsimp [q]; omega
  have evenQ : 2 ∣ q := by
    rw [← even_iff_two_dvd]
    obtain ⟨b, hb⟩ := evenBase
    obtain ⟨p, hp⟩ := evenP
    exact ⟨p - b, by dsimp [q]; omega⟩
  have dvd : Nat.setGcd S ∣ q := gcd.elim (fun h ↦ h.symm ▸ one_dvd q)
    (fun h ↦ h.symm ▸ evenQ)
  obtain ⟨us, mem, total, bound⟩ := hit q (by dsimp [q]; omega) dvd
  have counts (s : ℕ) : us.count s ≤ (ps.map CycleSwitch.increment).count s := by
    by_cases used : s ∈ us
    · exact List.count_le_length.trans (bound.trans (enough s (mem s used)))
    · simp [List.count_eq_zero_of_not_mem used]
  have len : (ps.map fun p ↦ p.piece.lo).sum + us.sum = P := by
    rw [total]
    exact exactLength
  exact len ▸ cycle_length_of_switches ps us separate joined wrap counts (len.symm ▸ large)

/-- The three paths produced by the closure network have an even pair.
The cycle uses those two paths without repeating internal vertices. -/
theorem exists_even_theta_pair (T : Theta G) :
    ∃ i j : Fin 3, i ≠ j ∧ Even ((T.route i).length + (T.route j).length) ∧
      HasCycleLength G ((T.route i).length + (T.route j).length) := by
  have pair : ∀ {i j : Fin 3}, i ≠ j →
      Even ((T.route i).length + (T.route j).length) →
      ∃ i j : Fin 3, i ≠ j ∧ Even ((T.route i).length + (T.route j).length) ∧
        HasCycleLength G ((T.route i).length + (T.route j).length) := by
    intro i j different parity
    refine ⟨i, j, different, parity, T.left,
      (T.route i).append (T.route j).reverse, T.pair_cycle different, ?_⟩
    simp
  by_cases h01 : Even ((T.route 0).length + (T.route 1).length)
  · exact pair (by decide) h01
  by_cases h02 : Even ((T.route 0).length + (T.route 2).length)
  · exact pair (by decide) h02
  apply pair (i := 1) (j := 2) (by decide)
  simp only [even_iff_two_dvd] at h01 h02 ⊢
  omega

/-- Close at the precise target when the three-arm routing step has supplied
cyclic arrangements for the three pairs. The deficits are between `3 * L`
and `18 * L`, as in the expander argument. -/
theorem exact_even_cycle_of_theta_switches (S : Set ℕ) (positive : ∀ s ∈ S, 0 < s)
    (gcd : Nat.setGcd S = 1 ∨ Nat.setGcd S = 2) :
    ∃ N : ℕ, ∀ (L P : ℕ) (T : Theta G), N ≤ 3 * L → 3 ≤ P → Even P →
      (∀ i j : Fin 3, i ≠ j →
        let base := (T.route i).length + (T.route j).length
        base + 3 * L ≤ P ∧ P ≤ base + 18 * L ∧
        ∃ ps : List (CycleSwitch G),
          (ps.map fun p ↦ p.piece.lo).sum = base ∧
          (ps.map CycleSwitch.piece).Pairwise (fun a b ↦ Disjoint a.carrier b.carrier) ∧
          (ps.map CycleSwitch.piece).IsChain RoutePiece.Joins ∧
          (∀ p ∈ (ps.map CycleSwitch.piece).getLast?,
            ∀ q ∈ (ps.map CycleSwitch.piece).head?, p.Joins q) ∧
          ∀ s ∈ S, 18 * L ≤ (ps.map CycleSwitch.increment).count s) →
      HasCycleLength G P := by
  obtain ⟨N, close⟩ := exact_even_cycle_of_switches (G := G) S positive gcd
  refine ⟨N, ?_⟩
  intro L P T enough large evenP arms
  obtain ⟨i, j, ne, evenBase, _⟩ := exists_even_theta_pair T
  obtain ⟨lo, hi, ps, base, separate, joined, wrap, counts⟩ := arms i j ne
  apply close ps P separate joined wrap (by rwa [base]) evenP large
  · rw [base]
    omega
  · intro s hs
    rw [base]
    exact (show P - ((T.route i).length + (T.route j).length) ≤ 18 * L by omega).trans
      (counts s hs)

/-- Edges with one endpoint on either side of the cut. The `Sym2` edge set
counts each undirected edge only once. -/
def cutEdges (G : SimpleGraph V) (U : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ U, ∃ v ∉ U, e = s(u, v)}

/-- The distinguished vertex lies on a simple cycle of length at most `m₀`. -/
def RootOnShortCycle (G : SimpleGraph V) (o : V) (m₀ : ℕ) : Prop :=
  ∃ a, ∃ c : G.Walk a a, c.IsCycle ∧ c.length ≤ m₀ ∧ o ∈ c.support

/-- The finite graph hypotheses of the bounded-degree expander theorem.
The short-cycle density counts vertices, not the cycles themselves. -/
def Eligible {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (h η : ℝ) (m₀ : ℕ) : Prop :=
  3 ≤ n ∧ G.Connected ∧ (∀ v, (G.induce ({v}ᶜ : Set (Fin n))).Connected) ∧
  (∀ v, 3 ≤ (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard ≤ D) ∧
  (∀ U : Set (Fin n), 2 * U.ncard ≤ n → h * U.ncard ≤ (cutEdges G U).ncard) ∧
  η * n ≤ ({v | RootOnShortCycle G v m₀} : Set (Fin n)).ncard

/-- The first conclusion of §6.19, for fixed degree, expansion and
short-cycle parameters. -/
def ExactEvenCycleWindow (D : ℕ) (h η : ℝ) (m₀ : ℕ) : Prop :=
  ∃ C > 0, ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
    Eligible G D h η m₀ → ∀ P : ℕ, Even P → C * Real.log n ≤ P →
      (P : ℝ) ≤ c * Real.sqrt n → HasCycleLength G P

/-- Failure of the window theorem supplies the sequence used in the
contradiction argument, with orders tending to infinity and missing even
lengths arbitrarily far past `log n` but arbitrarily small relative to `√n`. -/
theorem exists_missing_lengths_of_not_window {D m₀ : ℕ} {h η : ℝ}
    (failure : ¬ ExactEvenCycleWindow D h η m₀) :
    ∃ (n : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (n j))) (P : ℕ → ℕ),
      ∀ j, j + 2 ≤ n j ∧ Eligible (G j) D h η m₀ ∧ Even (P j) ∧
        ((j : ℝ) + 1) * Real.log (n j) ≤ P j ∧
        ((j : ℝ) + 1) * P j ≤ Real.sqrt (n j) ∧ ¬ HasCycleLength (G j) (P j) := by
  classical
  have missing (j : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (P : ℕ),
      j + 2 ≤ n ∧ Eligible G D h η m₀ ∧ Even P ∧
        ((j : ℝ) + 1) * Real.log n ≤ P ∧ ((j : ℝ) + 1) * P ≤ Real.sqrt n ∧
        ¬ HasCycleLength G P := by
    by_contra! none
    have pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    apply failure
    refine ⟨(j : ℝ) + 1, pos, 1 / ((j : ℝ) + 1), by positivity, j + 2, ?_⟩
    intro n hn G eligible P even lo hi
    apply none n G P hn eligible even lo
    rw [one_div, inv_mul_eq_div] at hi
    simpa only [mul_comm] using (le_div_iff₀ pos).mp hi
  choose n G P facts using missing
  exact ⟨n, G, P, facts⟩

open scoped BigOperators

/-- For independent walks with a symmetric transition kernel, the sum of
products of the two marginal probabilities is a single kernel entry. -/
theorem meeting_sum_eq_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (symm : K.IsSymm) (u v : ι) (b c : ℕ) :
    ∑ z, (K ^ b) u z * (K ^ c) v z = (K ^ (b + c)) u v := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [(symm.pow c).apply v z])

private theorem geometric_tail_le (ρ : ℝ) (nonneg : 0 ≤ ρ) (ltOne : ρ < 1) (m k : ℕ) :
    (∑ b ∈ Finset.range m, if k ≤ b then ρ ^ b else 0) ≤ ρ ^ k / (1 - ρ) := by
  rw [← Finset.sum_filter]
  have eq : (Finset.range m).filter (k ≤ ·) = Finset.Ico k m := by
    ext b
    simp [and_comm]
  rw [eq]
  exact geom_sum_Ico_le_of_lt_one nonneg ltOne

/-- Sum the pairwise meeting contributions after either time index reaches
`k`. This is the finite union-bound sum before converting to probabilities
on the common walk space. -/
theorem meeting_tail_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (symm : K.IsSymm) (u v : ι) (ρ : ℝ)
    (nonneg : 0 ≤ ρ) (ltOne : ρ < 1)
    (mixing : ∀ t : ℕ, (K ^ t) u v ≤ 1 / (Fintype.card ι : ℝ) + ρ ^ t)
    (m k : ℕ) :
    (∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m,
      if k ≤ b ∨ k ≤ c then ∑ z, (K ^ b) u z * (K ^ c) v z else 0) ≤
      (m : ℝ) ^ 2 / Fintype.card ι + 2 * (ρ ^ k / (1 - ρ)) * (1 / (1 - ρ)) := by
  let R := Finset.range m
  let B := ∑ b ∈ R, ρ ^ b
  let A := ∑ b ∈ R, if k ≤ b then ρ ^ b else 0
  have zeroDiv : 0 ≤ (1 : ℝ) / (Fintype.card ι : ℝ) := by positivity
  have hA : A ≤ ρ ^ k / (1 - ρ) := geometric_tail_le ρ nonneg ltOne m k
  have hB : B ≤ 1 / (1 - ρ) := by
    simpa [R, B] using geometric_tail_le ρ nonneg ltOne m 0
  have aNonneg : 0 ≤ A := Finset.sum_nonneg (fun b _ ↦ by
    split <;> (first | exact pow_nonneg nonneg _ | exact le_rfl))
  have bNonneg : 0 ≤ B := Finset.sum_nonneg (fun b _ ↦ pow_nonneg nonneg _)
  have product : A * B ≤ (ρ ^ k / (1 - ρ)) * (1 / (1 - ρ)) :=
    mul_le_mul hA hB bNonneg (aNonneg.trans hA)
  calc
    _ ≤ ∑ b ∈ R, ∑ c ∈ R, (1 / (Fintype.card ι : ℝ) +
        (if k ≤ b then ρ ^ b else 0) * ρ ^ c +
        ρ ^ b * (if k ≤ c then ρ ^ c else 0)) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      have h := mixing (b + c)
      rw [pow_add ρ] at h
      have nn := mul_nonneg (pow_nonneg nonneg b) (pow_nonneg nonneg c)
      by_cases hb : k ≤ b <;> by_cases hc : k ≤ c <;>
        simp only [hb, hc, if_true, if_false, true_or, false_or, zero_mul, mul_zero,
          meeting_sum_eq_power K symm] <;> linarith
    _ = (m : ℝ) ^ 2 / Fintype.card ι + A * B + B * A := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      simp [A, B, R]
      ring
    _ ≤ _ := by linarith [mul_comm A B]

end Erdos64.ExpanderExactCycles
