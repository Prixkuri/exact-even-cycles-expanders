import Erdos64.ExpanderDegreeTraceRoutes

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph Finset ExpanderExactCycles
open scoped Classical
open private localWalkMean_mono_on_traces localWalkMean_const from Erdos64.ExpanderEscapeArcs
open private half_mean_nonneg from Erdos64.ExpanderDegreeMeetingLimit

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

private noncomputable abbrev halfMean := localWalkMean (lazySuccessors G) (localHalfLazy G)

/-- Retaining only the traces reaching a given vertex at a deterministic time
costs at most the continuation mean started at that vertex. -/
theorem half_restart_le (degrees : ∀ u, 0 < G.degree u)
    (m h : ℕ) (r u : V) (f : List V → ℝ) (nn : ∀ xs, 0 ≤ f xs) :
    halfMean G (h+m) r (fun xs ↦ if xs[m]? = some u then f (xs.drop m) else 0) ≤
      halfMean G h u f := by
  let M := localWalkMean (lazySuccessors G) (localHalfLazy G)
  have valid a b (_ : b ∈ lazySuccessors G a) : True := trivial
  induction m generalizing r with
  | zero =>
    by_cases eq : r = u
    · subst r
      apply localWalkMean_mono_on_traces (localHalfLazy_nonneg G) valid
      intro xs _ hx _
      simpa [List.head?_eq_getElem?] using
        (show (if xs.head? = some u then f xs else 0) ≤ f xs by simp [hx])
    · apply le_trans _ (half_mean_nonneg G h u f nn)
      rw [← localWalkMean_const (localHalfLazy_row G degrees) h r 0]
      apply localWalkMean_mono_on_traces (localHalfLazy_nonneg G) valid
      intro xs _ hx _
      have ne : xs[0]? ≠ some u := by simpa [← List.head?_eq_getElem?, hx] using eq
      simp [ne, localWalkMean_const (localHalfLazy_row G degrees)]
  | succ m ih =>
    simp only [Nat.add_succ, localWalkMean, List.getElem?_cons_succ, List.drop_succ_cons]
    calc
      _ ≤ ∑ z ∈ lazySuccessors G r, localHalfLazy G r z * M h u f :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z) (localHalfLazy_nonneg G r z)
      _ = _ := by rw [← sum_mul, localHalfLazy_row G degrees, one_mul]

/-- The same deterministic restart bound for a simultaneous event concerning
two independently sampled traces, allowing different restart times. -/
theorem half_pair_restart_le (degrees : ∀ u, 0 < G.degree u)
    (i j n m : ℕ) (r s u v : V) (f : List V → List V → ℝ)
    (nn : ∀ xs ys, 0 ≤ f xs ys) :
    halfMean G (n+i) r (fun xs ↦ halfMean G (m+j) s (fun ys ↦
      if xs[i]? = some u ∧ ys[j]? = some v then f (xs.drop i) (ys.drop j) else 0)) ≤
      halfMean G n u (fun xs ↦ halfMean G m v (f xs)) := by
  apply le_trans _ (half_restart_le G degrees i n r u (fun xs ↦ halfMean G m v (f xs))
    (fun xs ↦ half_mean_nonneg G m v (f xs) (nn xs)))
  apply localWalkMean_mono_on_traces (localHalfLazy_nonneg G) (fun _ _ _ ↦ True.intro)
  intro xs _ _ _
  by_cases hx : xs[i]? = some u
  · simpa only [hx,true_and,if_pos] using half_restart_le G degrees j m s v (f (xs.drop i)) (nn _)
  · simp [hx,localWalkMean_const (localHalfLazy_row G degrees)]

/-- Probability of traversing the prescribed walk in its prescribed order. -/
noncomputable def halfWalkWeight : {u v : V} → G.Walk u v → ℝ
  | _, _, .nil => 1
  | a, _, @Walk.cons _ _ _ b _ _ tail => localHalfLazy G a b * halfWalkWeight tail

theorem halfWalkWeight_pos (degrees : ∀ u, 0 < G.degree u) {u v : V} (p : G.Walk u v) :
    0 < halfWalkWeight G p := by
  induction p with
  | nil => simp [halfWalkWeight]
  | @cons a b v edge tail ih =>
    have da : (0 : ℝ) < G.degree a := by exact_mod_cast degrees a
    have h : 0 < localHalfLazy G a b := by simp [localHalfLazy,edge,edge.ne,da]
    exact mul_pos h ih

/-- Force a specified finite prefix, then evaluate an arbitrary nonnegative
payoff on the resulting concatenated trace. -/
theorem half_force_walk {u v : V} (p : G.Walk u v)
    (n : ℕ) (f : List V → ℝ) (nn : ∀ xs, 0 ≤ f xs) :
    halfWalkWeight G p * halfMean G n v (fun xs ↦ f (p.support.dropLast ++ xs)) ≤
      halfMean G (n+p.length) u f := by
  induction p generalizing f with
  | nil => simp [halfWalkWeight]
  | @cons a b v edge tail ih =>
    have entry : b ∈ lazySuccessors G a := by simp [lazySuccessors,edge]
    simp only [halfWalkWeight,Walk.length_cons,Nat.add_succ,localWalkMean,mul_assoc]
    have sub := mul_le_mul_of_nonneg_left (ih (fun xs ↦ f (a :: xs)) (fun _ ↦ nn _))
      (localHalfLazy_nonneg G a b)
    have step := single_le_sum (f := fun w ↦ localHalfLazy G a w *
      halfMean G (n+tail.length) w (fun xs ↦ f (a :: xs)))
      (fun w _ ↦ mul_nonneg (localHalfLazy_nonneg G a w)
        (half_mean_nonneg G _ _ _ (fun _ ↦ nn _))) entry
    simpa [Walk.support_cons,List.dropLast_cons_of_ne_nil,Walk.support_ne_nil] using sub.trans step

end Erdos64.ExpanderDegreeMoments
