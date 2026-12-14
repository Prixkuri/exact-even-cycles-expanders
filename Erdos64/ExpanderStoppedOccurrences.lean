import Erdos64.ExpanderPackedOccurrences

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- First time that the erased path has m edges, capped at T. -/
noncomputable def erasedStop (zs : List V) (m T : ℕ) : ℕ :=
  Nat.find (show ∃ t, t = T ∨ (chronologicalErase (zs.take (t+1))).length = m+1 from
    ⟨T,Or.inl rfl⟩)

theorem erasedStop_le_iff (zs : List V) (m T t : ℕ) :
    erasedStop zs m T ≤ t ↔ T ≤ t ∨
      ∃ j ≤ t, (chronologicalErase (zs.take (j+1))).length = m+1 := by
  unfold erasedStop
  constructor
  · intro h
    rcases Nat.find_spec (show ∃ j, j = T ∨ (chronologicalErase (zs.take (j+1))).length = m+1
        from ⟨T,Or.inl rfl⟩) with e | hit
    · exact Or.inl (e ▸ h)
    · exact Or.inr ⟨_,h,hit⟩
  · rintro (h | ⟨j,h,hit⟩)
    · exact (Nat.find_min' _ (Or.inl rfl)).trans h
    · exact (Nat.find_min' _ (Or.inr hit)).trans h

/-- Agreement through time t determines whether the stop has occurred. -/
theorem erasedStop_prefix {xs ys : List V} {m T t : ℕ} (same : xs.take (t+1) = ys.take (t+1)) :
    erasedStop xs m T ≤ t ↔ erasedStop ys m T ≤ t := by
  have pref (j) (hj : j ≤ t) : xs.take (j+1) = ys.take (j+1) := by
    have h := congrArg (List.take (j+1)) same
    simpa [List.take_take,Nat.min_eq_left (Nat.succ_le_succ hj)] using h
  simp only [erasedStop_le_iff]
  apply or_congr_right
  constructor
  · rintro ⟨j,hj,hit⟩
    exact ⟨j,hj,by rwa [← pref j hj]⟩
  · rintro ⟨j,hj,hit⟩
    exact ⟨j,hj,by rwa [pref j hj]⟩

theorem erased_length_le_time (zs : List V) (t : ℕ) :
    (chronologicalErase (zs.take t)).length ≤ t := by
  induction t with
  | zero => simp [chronologicalErase]
  | succ t ih => exact (erased_take_succ_length_le zs t).trans (Nat.succ_le_succ ih)

/-- Early and late counts supply both the exact stopped length and the
separated alternatives on that very prefix. -/
theorem stopped_packing_of_counts [Fintype V] (G : SimpleGraph V)
    {D B k m T s : ℕ} (cap : ∀ u,G.degree u ≤ D) (early late : Finset ℕ)
    (zs : List V) (requests : List ℕ)
    (earlyRoom : ∀ j ∈ early,j+k+B ≤ m) (lateRoom : ∀ j ∈ late,j+k+B ≤ T)
    (earlyCount : ∀ a ∈ requests, ((requests.length * rootedBallBound D (B+B) : ℕ) : ℝ) ≤
      ∑ j ∈ early,eventIndicator (FullArcAtTime G B a (j+k) zs))
    (lateCount : (m+1 : ℝ) ≤ ∑ j ∈ late,eventIndicator (FullArcAtTime G B s (j+k) zs)) :
    let t := erasedStop zs m T
    m ≤ t ∧ t ≤ T ∧ (chronologicalErase (zs.take (t+1))).length = m+1 ∧
    ∃ roots : List V,
      List.Forall₂ (fun a u ↦ ∃ w : ArcWitness G u B a, ∃ l r : List V,
        chronologicalErase (zs.take (t+1)) = l ++ w.short.support ++ r ∧
        ∀ v ∈ l ++ r, v ∉ w.region) requests roots ∧
      roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v) := by
  obtain ⟨t,deadline,len,first⟩ := first_erased_length_of_indicator_sum late lateRoom lateCount
  have eq : erasedStop zs m T = t := by
    apply le_antisymm ((erasedStop_le_iff ..).2 (Or.inr ⟨t,le_rfl,len⟩))
    by_contra! lt
    rcases (erasedStop_le_iff ..).1 (le_refl (erasedStop zs m T)) with capHit | ⟨j,hj,hit⟩
    · omega
    · exact (first j (by omega)).ne hit
  have lower := erased_length_le_time zs (t+1)
  rw [len] at lower
  dsimp only
  rw [eq]
  exact ⟨by omega,deadline,len,pack_retained_of_indicator_sums G cap early zs requests
    (fun j hj ↦ (earlyRoom j hj).trans (by omega)) earlyCount⟩

theorem erasedStop_eq_prefix {xs ys : List V} {m T t : ℕ} (same : xs.take (t+1) = ys.take (t+1)) :
    erasedStop xs m T = t ↔ erasedStop ys m T = t := by
  have cur := erasedStop_prefix (m := m) (T := T) same
  cases t with
  | zero => omega
  | succ j =>
    have prevEq := congrArg (List.take (j+1)) same
    simp only [List.take_take,Nat.min_eq_left (Nat.le_succ (j+1))] at prevEq
    have prev := erasedStop_prefix (m := m) (T := T) prevEq
    omega

open private walkMean_start from Erdos64.ExpanderArcOccurrences

omit [DecidableEq V] in
/-- Split a finite trajectory at a deterministic time, retaining the full
observed prefix and restarting the remaining walk at its last vertex. -/
theorem walkMean_split_prefix [Fintype V] (K : Matrix V V ℝ) (t L : ℕ) (u : V) (f : List V → ℝ) :
    walkMean K (t+L) u f = walkMean K t u (fun xs ↦
      walkMean K L (xs.getLastD u) (fun ys ↦ f (xs ++ ys.tail))) := by
  induction t generalizing u f with
  | zero =>
    simp only [Nat.zero_add,walkMean,List.singleton_append]
    exact walkMean_start K L u _ _ (by simp)
  | succ t ih =>
    rw [Nat.succ_add,walkMean,walkMean]
    apply sum_congr rfl
    intro v _
    rw [ih]
    congr 1
    apply walkMean_start
    intro ys
    congr 1

/-- On the event that the stop equals t, the remaining L steps are
integrated from the observed endpoint with the original transition kernel. -/
theorem walkMean_on_stop [Fintype V] (K : Matrix V V ℝ) (t L m T : ℕ) (u : V)
    (f : List V → ℝ) :
    walkMean K (t+L) u (fun zs ↦ if erasedStop zs m T = t then f zs else 0) =
      walkMean K t u (fun xs ↦ walkMean K L (xs.getLastD u) (fun ys ↦
        if erasedStop xs m T = t then f (xs ++ ys.tail) else 0)) := by
  rw [walkMean_split_prefix]
  simp only [walkMean_eq_sum_weight]
  apply sum_congr rfl
  intro trace _
  congr 1
  apply sum_congr rfl
  intro rest _
  congr 1
  let xs := u :: List.ofFn trace
  have len : xs.length = t+1 := by simp [xs]
  have same : (xs ++ List.ofFn rest).take (t+1) = xs.take (t+1) :=
    List.take_append_of_le_length len.ge
  simp only [List.tail_cons]
  by_cases h : erasedStop xs m T = t
  · exact (if_pos ((erasedStop_eq_prefix same).2 h)).trans (if_pos h).symm
  · exact (if_neg (fun e ↦ h ((erasedStop_eq_prefix same).1 e))).trans (if_neg h).symm

end Erdos64.ExpanderExactCycles
