import Erdos64.ExpanderFullOccurrences

namespace Erdos64.ExpanderExactCycles

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

open private getElem?_of_mem_tail from Erdos64.ExpanderWalkWindows

/-- An occurrence counted on the complete trajectory supplies one fixed
alternative at every prefix ending after the short route. -/
theorem FullArcAtTime.retained {B s i : ℕ} {zs : List V} (hit : FullArcAtTime G B s i zs) :
    ∃ (u : V) (a : ArcWitness G u B s) (tail : List V),
      (zs.drop i).head? = some u ∧ zs.count u = 1 ∧ zs.idxOf u = i ∧
      zs = zs.take i ++ a.short.support ++ tail ∧
      ∀ m : ℕ, ∃ l r : List V,
        chronologicalErase (zs.take (i + a.short.support.length + m)) = l ++ a.short.support ++ r ∧
        ∀ v ∈ l ++ r, v ∉ a.region := by
  obtain ⟨u,a,head,tail,rest,safe⟩ := hit
  have drop : zs.drop i = a.short.support ++ tail := by
    cases he : zs.drop i with
    | nil => simp [he] at head
    | cons v vs =>
      simp [he] at head rest
      rw [a.short.support_eq_cons]
      simp [head,rest]
  have decomp : zs = zs.take i ++ a.short.support ++ tail := by
    rw [List.append_assoc, ← drop, List.take_append_drop]
  have before : (zs.take (i+1)).reverse.tail.reverse = zs.take i := by
    rw [List.take_add,drop]
    conv_lhs => rw [a.short.support_eq_cons]
    simp
  have enough : i ≤ zs.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h.le] at head
    simp at head
  have inShort : u ∈ a.short.support := a.short.start_mem_support
  have inside := a.short_inside u inShort
  have left : u ∉ zs.take i := by
    intro mem
    rw [← before] at mem
    obtain ⟨t,pos,ht⟩ := getElem?_of_mem_tail (List.mem_reverse.mp mem)
    exact safe.1 t u pos ht inside
  have right : u ∉ tail := by
    intro mem
    obtain ⟨t,pos,ht⟩ := getElem?_of_mem_tail (xs := a.tip :: tail) mem
    exact safe.2.1 t u pos ht inside
  have unique : zs.count u = 1 := by
    conv_lhs => rw [decomp]
    simp [List.count_append, List.count_eq_zero_of_not_mem left, List.count_eq_zero_of_not_mem right,
      List.count_eq_one_of_mem a.short_path.support_nodup inShort]
  have index : zs.idxOf u = i := by
    conv_lhs => rw [decomp, List.append_assoc, List.idxOf_append_of_notMem left, a.short.support_eq_cons]
    simp [enough]
  refine ⟨u,a,tail,head,unique,index,decomp,fun m ↦ ?_⟩
  have initial : (tail.take m).IsPrefix (a.tip :: tail).tail := List.take_prefix ..
  obtain ⟨l,r,eq,avoid⟩ := arc_preserved_after_erasure safe a.short_path.support_nodup a.short_inside initial
  rw [before] at eq
  refine ⟨l,r,?_,avoid⟩
  have pref : zs.take (i + a.short.support.length + m) = zs.take i ++ a.short.support ++ tail.take m := by
    conv_lhs => rw [decomp]
    have len : (zs.take i ++ a.short.support).length = i + a.short.support.length := by simp [enough]
    rw [← len,List.take_append]
    rw [List.take_of_length_le (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  rwa [pref]

/-- Successes whose short routes have ended by time T give distinct vertices
of the same erased prefix. The increments may vary with the start times. -/
theorem card_successes_le_erased_length {B T : ℕ} {zs : List V} (I : Finset ℕ)
    (hits : ∀ i ∈ I, ∃ s, FullArcAtTime G B s i zs) (room : ∀ i ∈ I, i+B ≤ T) :
    I.card ≤ (chronologicalErase (zs.take (T+1))).length := by
  classical
  let route := chronologicalErase (zs.take (T+1))
  have covers : I ⊆ route.toFinset.image (fun u ↦ zs.idxOf u) := by
    intro i hi
    obtain ⟨s,hit⟩ := hits i hi
    obtain ⟨u,a,_,_,_,index,_,keep⟩ := hit.retained
    have size := a.length_bound
    have bound := room i hi
    have avail : i + a.short.support.length ≤ T+1 := by rw [a.short.length_support]; omega
    obtain ⟨l,r,eq,_⟩ := keep (T+1-(i+a.short.support.length))
    rw [Nat.add_sub_of_le avail] at eq
    apply Finset.mem_image.mpr
    refine ⟨u,List.mem_toFinset.mpr ?_, index⟩
    change u ∈ chronologicalErase _
    rw [eq]
    simp [a.short.start_mem_support]
  exact (Finset.card_le_card covers).trans (Finset.card_image_le.trans (List.toFinset_card_le ..))

open private eraseStep from Erdos64.ExpanderWalkWindows

theorem erased_take_succ_length_le (zs : List V) (t : ℕ) :
    (chronologicalErase (zs.take (t+1))).length ≤ (chronologicalErase (zs.take t)).length+1 := by
  rw [List.take_add_one]
  simp only [chronologicalErase,List.length_reverse,List.foldl_append]
  cases zs[t]? with
  | none => simp
  | some v =>
    simp only [Option.toList_some,List.foldl_cons,List.foldl_nil]
    unfold eraseStep
    split
    · exact (List.dropWhile_sublist _).length_le.trans (Nat.le_succ _)
    · simp

/-- The first prefix reaching the requested edge length has that exact
length, even when a later step erases many vertices at once. -/
theorem first_erased_length_of_successes {B T m : ℕ} {zs : List V} (I : Finset ℕ)
    (hits : ∀ i ∈ I, ∃ s, FullArcAtTime G B s i zs) (room : ∀ i ∈ I, i+B ≤ T)
    (many : m+1 ≤ I.card) :
    ∃ t ≤ T, (chronologicalErase (zs.take (t+1))).length = m+1 ∧
      ∀ j < t, (chronologicalErase (zs.take (j+1))).length < m+1 := by
  classical
  let f (t : ℕ) := (chronologicalErase (zs.take (t+1))).length
  have endpt : m+1 ≤ f T := many.trans (card_successes_le_erased_length I hits room)
  have ex : ∃ t, m+1 ≤ f t := ⟨T,endpt⟩
  have small (j) (hj : j < Nat.find ex) : f j < m+1 :=
    lt_of_not_ge (Nat.find_min ex hj)
  refine ⟨Nat.find ex,Nat.find_min' ex endpt,le_antisymm ?_ (Nat.find_spec ex),small⟩
  cases ht : Nat.find ex with
  | zero =>
    have step := erased_take_succ_length_le zs 0
    simpa [f,chronologicalErase] using step.trans (by simp [chronologicalErase])
  | succ j =>
    have prev := small j (by omega)
    exact (erased_take_succ_length_le zs (j+1)).trans (by change f j+1 ≤ m+1; omega)

/-- Direct form for the shifted indicator sum in the joint probability estimate. -/
theorem first_erased_length_of_indicator_sum {B T m k s : ℕ} {zs : List V} (I : Finset ℕ)
    (room : ∀ j ∈ I, j+k+B ≤ T)
    (many : (m+1 : ℝ) ≤ ∑ j ∈ I, eventIndicator (FullArcAtTime G B s (j+k) zs)) :
    ∃ t ≤ T, (chronologicalErase (zs.take (t+1))).length = m+1 ∧
      ∀ j < t, (chronologicalErase (zs.take (j+1))).length < m+1 := by
  classical
  let J := I.filter (fun j ↦ FullArcAtTime G B s (j+k) zs)
  have count : m+1 ≤ J.card := by
    simp only [eventIndicator,Finset.sum_boole] at many
    exact_mod_cast many
  apply first_erased_length_of_successes (B := B) (J.image (fun j ↦ j+k))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨s,(Finset.mem_filter.mp hj).2⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact room j (Finset.mem_filter.mp hj).1
  · rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)]

end Erdos64.ExpanderExactCycles
