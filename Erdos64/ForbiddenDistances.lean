import Erdos64.FiberGirth
import Erdos64.SpectralGrowth

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph

/-- For a forbidden even distance, walks from a common root that reach
marked endpoints must all use the same first edge. The endpoints of the
two walks are allowed to coincide. -/
theorem unique_first_step_of_forbidden_distance {V : Type*} {G : SimpleGraph V}
    (Y : Set V) {r : ℕ} (pos : 0 < r) (girth : 2*r < G.girth)
    (exclude : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ s : G.Walk x y, s.IsPath → s.length ≠ 2*r)
    {z x y : V} (p : G.Walk z x) (q : G.Walk z y) (hx : x ∈ Y) (hy : y ∈ Y)
    (lp : p.length = r) (lq : q.length = r)
    (np : ∀ i, i+2 ≤ p.length → p.getVert i ≠ p.getVert (i+2))
    (nq : ∀ i, i+2 ≤ q.length → q.getVert i ≠ q.getVert (i+2)) :
    p.getVert 1 = q.getVert 1 := by
  by_contra diff
  let s := p.reverse.append q
  have length : s.length = 2*r := by simp [s,lp,lq,two_mul]
  have left (i : ℕ) (h : i ≤ r) : s.getVert i = p.getVert (r-i) := by
    simp only [s, Walk.getVert_append,Walk.length_reverse,lp,Walk.getVert_reverse]
    split_ifs with lt
    · rfl
    · have : i = r := by omega
      simp [this]
  have right (i : ℕ) (h : r ≤ i) : s.getVert i = q.getVert (i-r) := by
    simp [s,Walk.getVert_append,lp,not_lt.mpr h]
  have path : s.IsPath := by
    apply FiberCollision.path_of_no_reverse_lt_girth _ _ (length ▸ girth)
    intro i hi
    rw [length] at hi
    by_cases early : i+2 ≤ r
    · rw [left i (by omega),left _ early,show r-i = (r-(i+2))+2 by omega]
      exact (np _ (by omega)).symm
    by_cases late : r ≤ i
    · rw [right i late,right _ (by omega),show i+2-r = (i-r)+2 by omega]
      exact nq _ (by omega)
    rw [left i (by omega),right _ (by omega),show r-i = 1 by omega,show i+2-r = 1 by omega]
    exact diff
  have ne : x ≠ y := by
    rintro rfl
    have eq := path.getVert_injOn (x₁ := 0) (x₂ := s.length)
      (by simp) (by simp) (by simp)
    omega
  exact exclude x hx y hy ne s path length

section StationaryWalk
open Nonbacktracking SpectralGrowth
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reversing the two darts preserves the probability of the transition
in reverse order, since both denominators use the degree of the junction. -/
private theorem reverse_step (d e : G.Dart) : uniformStep G d e = uniformStep G e.symm d.symm := by
  by_cases h : CanFollow d e
  · have same : d.snd = e.fst := h.1
    simp [uniformStep,h,(canFollow_symm_iff d e).mp h]
    exact congrArg (fun v => G.degree v - 1) same
  · simp [uniformStep,h,(canFollow_symm_iff d e).not.mp h]

/-- Time reversal for a stationary window of any length, with its
initial and final darts fixed. The uniform initial mass is common to
both sides. -/
theorem reverse_window (k : ℕ) (d e : G.Dart) :
    (Matrix.of (uniformStep G)^k) d e =
      (Matrix.of (uniformStep G)^k) e.symm d.symm := by
  let P : Matrix G.Dart G.Dart ℝ := Matrix.of (uniformStep G)
  change (P^k) d e = (P^k) e.symm d.symm
  induction k generalizing d e with
  | zero =>
    by_cases eq : d = e
    · simp [eq,Matrix.one_apply]
    · have ne : e.symm ≠ d.symm := fun h => eq (by simpa using (congrArg Dart.symm h).symm)
      simp [eq,ne,Matrix.one_apply]
  | succ k ih =>
    conv_lhs => rw [pow_succ',Matrix.mul_apply]
    conv_rhs => rw [pow_succ,Matrix.mul_apply]
    let rev : G.Dart ≃ G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
    apply Fintype.sum_equiv rev
    intro a
    change P d a * (P^k) a e = (P^k) e.symm a.symm * P a.symm d.symm
    rw [ih a e,mul_comm,show P d a = P a.symm d.symm from reverse_step G d a]

end StationaryWalk

end Erdos64.FixedOrdinaryGirth
