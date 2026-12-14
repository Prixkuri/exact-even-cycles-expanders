import Erdos64.ExpanderPairedBridges

namespace Erdos64.ExpanderExactCycles

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)

open private walkMean_take walkMean_sum walkMean_congr walkMean_const from Erdos64.ExpanderWalkWindows

/-- Integration against the actual capped stopping-prefix law. -/
noncomputable def stoppedPrefixMean (m T : ℕ) (u : V) (F : List V → ℝ) : ℝ :=
  ∑ t ∈ range (T+1),walkMean K t u (fun xs ↦ if erasedStop xs m T = t then F xs else 0)

/-- Disintegrate a full finite walk at its capped stopping time, keeping
both its stopped prefix and its continuation through L additional steps. -/
theorem walkMean_stopped_extension (row : ∀ u,∑ v,K u v = 1) {T L N : ℕ} (room : T+L ≤ N)
    (m : ℕ) (u : V) (F : List V → List V → ℝ) :
    walkMean K N u (fun zs ↦ let t := erasedStop zs m T
      F (zs.take (t+1)) (zs.take (t+L+1))) =
    stoppedPrefixMean K m T u (fun xs ↦ walkMean K L (xs.getLastD u)
      (fun ys ↦ F xs (xs ++ ys.tail))) := by
  classical
  let J (t : ℕ) (zs : List V) := if erasedStop zs m T = t then F (zs.take (t+1)) zs else 0
  have split (zs : List V) :
      (∑ t ∈ range (T+1),J t (zs.take (t+L+1))) =
        F (zs.take (erasedStop zs m T+1)) (zs.take (erasedStop zs m T+L+1)) := by
    have atTime (t) : erasedStop (zs.take (t+L+1)) m T = t ↔ erasedStop zs m T = t :=
      erasedStop_eq_prefix (by rw [List.take_take,Nat.min_eq_left (by omega)])
    have bound := (erasedStop_le_iff zs m T T).2 (Or.inl le_rfl)
    rw [sum_eq_single (erasedStop zs m T)]
    · simp [J,atTime,List.take_take]
    · intro t _ ne
      simp [J,atTime,Ne.symm ne]
    · simp [mem_range, Nat.lt_succ_of_le bound]
  calc
    _ = walkMean K N u (fun zs ↦ ∑ t ∈ range (T+1),J t (zs.take (t+L+1))) :=
      walkMean_congr K fun zs _ ↦ (split zs).symm
    _ = _ := by
      rw [walkMean_sum]
      apply sum_congr rfl
      intro t ht
      have within := mem_range.mp ht
      rw [walkMean_take K row _ _ (by omega)]
      unfold J
      rw [walkMean_on_stop]
      apply walkMean_congr
      intro xs len
      have pre (ys : List V) : (xs ++ ys.tail).take (t+1) = xs := by
        rw [← len,List.take_left]
      by_cases hit : erasedStop xs m T = t
      · simp [hit,pre]
      · simp [hit,walkMean_const K row]

omit [Fintype V] [DecidableEq V] in
private theorem lastD_append (xs ys : List V) (u : V) :
    (xs ++ ys).getLastD u = ys.getLastD (xs.getLastD u) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => simpa only [List.cons_append,List.getLastD_cons] using ih x

open private walkMean_start from Erdos64.ExpanderArcOccurrences

theorem walkMean_lastD (L : ℕ) (u d : V) (F : V → ℝ) :
    walkMean K L u (fun ys ↦ F (ys.getLastD d)) = (K^L).mulVec F u := by
  induction L generalizing u d with
  | zero => simp [walkMean]
  | succ L ih =>
    rw [walkMean,pow_succ',← Matrix.mulVec_mulVec]
    simp only [List.getLastD_cons,ih,Matrix.mulVec,dotProduct]

theorem walkMean_stopped_endpoint (row : ∀ u,∑ v,K u v = 1) {T L N : ℕ} (room : T+L ≤ N)
    (m : ℕ) (u : V) (F : List V → V → ℝ) :
    walkMean K N u (fun zs ↦ let t := erasedStop zs m T
      F (zs.take (t+1)) ((zs.take (t+L+1)).getLastD u)) =
    stoppedPrefixMean K m T u (fun xs ↦ ∑ v,(K^L) (xs.getLastD u) v * F xs v) := by
  have split := walkMean_stopped_extension K row room m u (fun xs zs ↦ F xs (zs.getLastD u))
  refine split.trans ?_
  congr 1
  funext xs
  rw [← show (K^L).mulVec (F xs) (xs.getLastD u) = ∑ v,(K^L) (xs.getLastD u) v * F xs v from rfl,
    ← walkMean_lastD K L (xs.getLastD u) u]
  apply walkMean_start
  intro ys
  simp only [List.tail_cons,lastD_append,List.getLastD_cons]

theorem stoppedPrefixMean_const (row : ∀ u,∑ v,K u v = 1) (T m : ℕ) (u : V) (c : ℝ) :
    stoppedPrefixMean K m T u (fun _ ↦ c) = c := by
  have h := walkMean_stopped_extension K row (T := T) (L := 0) (N := T) (by omega) m u (fun _ _ ↦ c)
  simpa only [walkMean_const K row] using h.symm

noncomputable def stoppedPrefix (m T : ℕ) (zs : List V) := zs.take (erasedStop zs m T+1)

noncomputable def extendedEndpoint (m T L : ℕ) (zs : List V) (u : V) :=
  (zs.take (erasedStop zs m T+L+1)).getLastD u

/-- Resample just the endpoint while retaining the original full-walk
measure on prefixes. This version can be applied successively to
independent coordinates. -/
theorem resample_extended_endpoint (row : ∀ u,∑ v,K u v = 1) {T L N : ℕ} (room : T+L ≤ N)
    (m : ℕ) (u : V) (F : List V → V → ℝ) :
    walkMean K N u (fun zs ↦ F (stoppedPrefix m T zs) (extendedEndpoint m T L zs u)) =
    walkMean K N u (fun zs ↦ let xs := stoppedPrefix m T zs
      ∑ v,(K^L) (xs.getLastD u) v * F xs v) := by
  rw [show walkMean K N u (fun zs ↦ F (stoppedPrefix m T zs) (extendedEndpoint m T L zs u)) =
    _ from walkMean_stopped_endpoint K row room m u F]
  exact (walkMean_stopped_extension K row (T := T) (L := 0) (N := N) (by omega) m u
    (fun xs _ ↦ ∑ v,(K^L) (xs.getLastD u) v * F xs v)).symm

end Erdos64.ExpanderExactCycles
