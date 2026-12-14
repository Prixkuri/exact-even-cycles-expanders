import Erdos64.ExpanderDegreeFullCounts
import Erdos64.ExpanderTimedPacking

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private ballFinset mem_ballFinset from Erdos64.ExpanderRootedBallLaws
open private getElem?_of_mem_tail from Erdos64.ExpanderWalkWindows
open private eq_cons_tail_of_head indicator_nn from Erdos64.ExpanderDegreeRetention

variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem HalfFullArcAtTime.forget {B D s i : ℕ} {zs : List V}
    (hit : HalfFullArcAtTime G B D s i zs) : FullArcAtTime G B s i zs := by
  obtain ⟨u,a,_,_,head,tail,route,safe⟩ := hit
  exact ⟨u,a,head,tail,route,safe⟩

variable [DecidableEq V]

/-- Keep the local degree bound of the actual witness when passing to any
erased prefix ending after that witness's short route. -/
theorem HalfFullArcAtTime.retained {B D s i : ℕ} {zs : List V}
    (hit : HalfFullArcAtTime G B D s i zs) :
    ∃ (u : V) (a : ArcWitness G u B s) (tail : List V),
      GoodBall G u (2*B) D ∧ (∀ z ∈ a.region, G.edist u z ≤ ((2*B : ℕ) : ENat)) ∧
      (zs.drop i).head? = some u ∧ zs.idxOf u = i ∧
      zs = zs.take i ++ a.short.support ++ tail ∧
      ∀ m : ℕ, ∃ l r : List V,
        chronologicalErase (zs.take (i + a.short.support.length + m)) = l ++ a.short.support ++ r ∧
        ∀ v ∈ l ++ r, v ∉ a.region := by
  obtain ⟨u,a,cap,rad,head,tail,rest,safe⟩ := hit
  have drop : zs.drop i = a.short.support ++ tail := by
    rw [a.short.support_eq_cons,List.cons_append,← rest]
    exact eq_cons_tail_of_head _ head
  have decomp : zs = zs.take i ++ a.short.support ++ tail := by
    rw [List.append_assoc,← drop,List.take_append_drop]
  have before : (zs.take (i+1)).reverse.tail.reverse = zs.take i := by
    rw [List.take_add,drop]
    conv_lhs => rw [a.short.support_eq_cons]
    simp
  have enough : i ≤ zs.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h.le] at head
    simp at head
  have left : u ∉ zs.take i := by
    intro mem
    rw [← before] at mem
    obtain ⟨t,pos,ht⟩ := getElem?_of_mem_tail (List.mem_reverse.mp mem)
    exact safe.1 t u pos ht (a.short_inside u a.short.start_mem_support)
  have index : zs.idxOf u = i := by
    conv_lhs => rw [decomp,List.append_assoc,List.idxOf_append_of_notMem left,a.short.support_eq_cons]
    simp [enough]
  refine ⟨u,a,tail,cap,rad,head,index,decomp,fun m ↦ ?_⟩
  have initial : (tail.take m).IsPrefix (a.tip :: tail).tail := List.take_prefix ..
  obtain ⟨l,r,eq,avoid⟩ := arc_preserved_after_erasure safe a.short_path.support_nodup a.short_inside initial
  rw [before] at eq
  refine ⟨l,r,?_,avoid⟩
  have pref : zs.take (i+a.short.support.length+m) = zs.take i ++ a.short.support ++ tail.take m := by
    conv_lhs => rw [decomp]
    have len : (zs.take i ++ a.short.support).length = i+a.short.support.length := by simp [enough]
    rw [← len,List.take_append,List.take_of_length_le (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  rwa [pref]

noncomputable def halfSuccessRoots (B D s k : ℕ) (I : Finset ℕ) (zs : List V) : Finset V :=
  univ.filter fun u ↦ ∃ j ∈ I, HalfFullArcAtTime G B D s (j+k) zs ∧ (zs.drop (j+k)).head? = some u

theorem halfSuccessRoots_card (B D s k : ℕ) (I : Finset ℕ) (zs : List V) :
    ∑ j ∈ I,eventIndicator (HalfFullArcAtTime G B D s (j+k) zs) ≤
      ((halfSuccessRoots G B D s k I zs).card : ℝ) := by
  rw [show (∑ j ∈ I,eventIndicator (HalfFullArcAtTime G B D s (j+k) zs)) =
    (((I.filter fun j ↦ HalfFullArcAtTime G B D s (j+k) zs).card : ℕ) : ℝ) by simp [eventIndicator]]
  apply Nat.cast_le.mpr
  have sub : (I.filter fun j ↦ HalfFullArcAtTime G B D s (j+k) zs) ⊆
      (halfSuccessRoots G B D s k I zs).image (fun u ↦ zs.idxOf u - k) := by
    intro j hj
    obtain ⟨mem,hit⟩ := mem_filter.mp hj
    obtain ⟨u,_,_,_,_,head,index,_⟩ := hit.retained
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,j,mem,hit,head⟩,by simp [index]⟩
  exact (card_le_card sub).trans card_image_le

theorem halfSuccessRoots_good {B D s k : ℕ} {I : Finset ℕ} {zs : List V} {u : V}
    (mem : u ∈ halfSuccessRoots G B D s k I zs) : GoodBall G u (2*B) D := by
  obtain ⟨j,_,⟨v,a,cap,rad,head,tail⟩,he⟩ := (mem_filter.mp mem).2
  exact (Option.some.inj (head.symm.trans he)) ▸ cap

theorem pack_half_success_roots {B D k : ℕ}
    (I : Finset ℕ) (zs : List V) (requests : List ℕ) (forbidden : Finset V)
    (many : ∀ s ∈ requests, forbidden.card + requests.length * rootedBallBound D (B+B) ≤
      (halfSuccessRoots G B D s k I zs).card) :
    ∃ roots : List V,
      List.Forall₂ (fun s u ↦ u ∈ halfSuccessRoots G B D s k I zs) requests roots ∧
      roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v) ∧
      ∀ u ∈ roots,u ∉ forbidden := by
  induction requests generalizing forbidden with
  | nil => exact ⟨[],.nil,.nil,by simp⟩
  | cons s ss ih =>
    let b := rootedBallBound D (B+B)
    have bp : 0 < b := by
      have positive (r : ℕ) : 0 < rootedBallBound D r := by cases r <;> simp [rootedBallBound]
      exact positive _
    have budget := many s (by simp)
    change forbidden.card + (ss.length+1)*b ≤ _ at budget
    rw [Nat.add_mul,Nat.one_mul] at budget
    obtain ⟨u,hu,free⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show forbidden.card < (halfSuccessRoots G B D s k I zs).card by omega)
    let ball := ballFinset G u (B+B)
    have cap := halfSuccessRoots_good G hu
    have cost : ball.card ≤ b := card_ballFinset_le_local G u _ (fun v hv ↦ by
      exact cap v (by simpa only [two_mul] using hv))
    obtain ⟨rest,typed,sep,out⟩ := ih (forbidden ∪ ball) (by
      intro t ht
      have le := many t (List.mem_cons_of_mem _ ht)
      change forbidden.card + (ss.length+1)*b ≤ _ at le
      rw [Nat.add_mul,Nat.one_mul] at le
      have union := Finset.card_union_le forbidden ball
      change (forbidden ∪ ball).card + ss.length*b ≤ _
      omega)
    refine ⟨u::rest,.cons hu typed,List.pairwise_cons.mpr ⟨?_,sep⟩,?_⟩
    · intro v hv
      exact lt_of_not_ge (fun close ↦ out v hv (mem_union_right _ (mem_ballFinset.mpr close)))
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact free
      · exact fun mem ↦ out v h (mem_union_left _ mem)

/-- The original time and the local degree bound refer to the same witness
that survives on the stopped, erased path. -/
def HalfTimedRetained (zs path : List V) (I : Finset ℕ) (B D k s : ℕ) (u : V) : Prop :=
  ∃ j ∈ I, ∃ a : ArcWitness G u B s, ∃ tail l r : List V,
    GoodBall G u (2*B) D ∧ (∀ z ∈ a.region,G.edist u z ≤ ((2*B : ℕ) : ENat)) ∧
    (zs.drop (j+k)).head? = some u ∧ zs.idxOf u = j+k ∧
    zs = zs.take (j+k) ++ a.short.support ++ tail ∧
    path = l ++ a.short.support ++ r ∧ ∀ z ∈ l ++ r,z ∉ a.region

def HalfPackedStopped (zs : List V) (I : Finset ℕ) (B D k m T : ℕ) (requests : List ℕ) : Prop :=
  let stop := erasedStop zs m T
  let path := chronologicalErase (zs.take (stop+1))
  m ≤ stop ∧ stop ≤ T ∧ path.length = m+1 ∧ ∃ roots : List V,
    List.Forall₂ (HalfTimedRetained G zs path I B D k) requests roots ∧
    roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v)

theorem half_stopped_packing_of_counts {B D k m T s : ℕ} (I J : Finset ℕ)
    (zs : List V) (requests : List ℕ)
    (earlyRoom : ∀ j ∈ I,j+k+B ≤ m) (lateRoom : ∀ j ∈ J,j+k+B ≤ T)
    (earlyCount : ∀ a ∈ requests, ((requests.length * rootedBallBound D (B+B) : ℕ) : ℝ) ≤
      ∑ j ∈ I,eventIndicator (HalfFullArcAtTime G B D a (j+k) zs))
    (lateCount : (m+1 : ℝ) ≤ ∑ j ∈ J,eventIndicator (HalfFullArcAtTime G B D s (j+k) zs)) :
    HalfPackedStopped G zs I B D k m T requests := by
  have hits : (m+1 : ℝ) ≤ ∑ j ∈ J,eventIndicator (FullArcAtTime G B s (j+k) zs) :=
    lateCount.trans (sum_le_sum fun j _ ↦ by
      by_cases hit : HalfFullArcAtTime G B D s (j+k) zs
      · simp only [eventIndicator,if_pos hit,if_pos (hit.forget),le_refl]
      · rw [show eventIndicator (HalfFullArcAtTime G B D s (j+k) zs) = 0 from if_neg hit]
        exact indicator_nn _)
  obtain ⟨t,deadline,len,first⟩ := first_erased_length_of_indicator_sum J lateRoom hits
  have eq : erasedStop zs m T = t := by
    apply le_antisymm ((erasedStop_le_iff ..).2 (Or.inr ⟨t,le_rfl,len⟩))
    by_contra! lt
    rcases (erasedStop_le_iff ..).1 (le_refl (erasedStop zs m T)) with capHit | ⟨j,hj,hit⟩
    · omega
    · exact (first j (by omega)).ne hit
  have lower := erased_length_le_time zs (t+1)
  rw [len] at lower
  obtain ⟨roots,typed,sep,_⟩ := pack_half_success_roots G I zs requests ∅ (by
    intro a ha
    simp only [card_empty,zero_add]
    exact Nat.cast_le.mp ((earlyCount a ha).trans (halfSuccessRoots_card G B D a k I zs)))
  dsimp [HalfPackedStopped]
  rw [eq]
  refine ⟨by omega,deadline,len,roots,typed.imp ?_,sep⟩
  intro a u hu
  obtain ⟨j,hj,hit,head⟩ := (mem_filter.mp hu).2
  obtain ⟨v,w,tail,good,rad,hv,idx,raw,keep⟩ := hit.retained
  obtain rfl := Option.some.inj (hv.symm.trans head)
  have bound := earlyRoom j hj
  have budget := w.length_bound
  have room : j+k+w.short.support.length ≤ t+1 := by rw [w.short.length_support]; omega
  obtain ⟨l,r,path,avoid⟩ := keep (t+1-(j+k+w.short.support.length))
  rw [Nat.add_sub_of_le room] at path
  exact ⟨j,hj,w,tail,l,r,good,rad,hv,idx,raw,path,avoid⟩

end Erdos64.ExpanderDegreeMoments
