import Erdos64.ExpanderClosingScales

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Keep the actual start on the original trajectory together with the
same short route on the stopped path and its alternative. -/
def TimedRetained (zs path : List V) (I : Finset ℕ) (B k s : ℕ) (u : V) : Prop :=
  ∃ j ∈ I, ∃ a : ArcWitness G u B s, ∃ tail l r : List V,
    (zs.drop (j+k)).head? = some u ∧ zs.idxOf u = j+k ∧
    zs = zs.take (j+k) ++ a.short.support ++ tail ∧
    path = l ++ a.short.support ++ r ∧ ∀ v ∈ l ++ r,v ∉ a.region

theorem timedPacking_of_period_counts {D B k m T : ℕ} {ε : ℝ} (S : Finset ℕ) (ne : S.Nonempty)
    (cap : ∀ u,G.degree u ≤ D) (I J : Finset ℕ) (zs : List V) (requests : List ℕ)
    (good : ¬periodShortfall G B k ε S {I,J} zs) (types : ∀ s ∈ requests,s ∈ S)
    (earlyRoom : ∀ j ∈ I,j+k+B ≤ m) (lateRoom : ∀ j ∈ J,j+k+B ≤ T)
    (early : ((requests.length*rootedBallBound D (B+B) : ℕ) : ℝ) ≤ ε*I.card/4)
    (late : (m+1 : ℝ) ≤ ε*J.card/4) :
    let t := erasedStop zs m T
    let path := chronologicalErase (zs.take (t+1))
    m ≤ t ∧ t ≤ T ∧ path.length = m+1 ∧ ∃ roots : List V,
      List.Forall₂ (TimedRetained G zs path I B k) requests roots ∧
      roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v) := by
  classical
  have counts (s) (hs : s ∈ S) (Q) (hq : Q ∈ ({I,J} : Finset (Finset ℕ))) :
      ε*Q.card/4 ≤ ∑ j ∈ Q,eventIndicator (FullArcAtTime G B s (j+k) zs) :=
    le_of_not_gt (fun h ↦ good ⟨s,hs,Q,hq,h⟩)
  obtain ⟨s,hs⟩ := ne
  have first (a) (ha : a ∈ requests) := early.trans (counts a (types a ha) I (by simp))
  obtain ⟨lo,hi,len,_⟩ := stopped_packing_of_counts G cap I J zs requests earlyRoom lateRoom first
    (late.trans (counts s hs J (by simp)))
  obtain ⟨roots,typed,sep,_⟩ := pack_success_roots G cap I zs requests ∅ (by
    intro a ha
    simp only [card_empty,zero_add]
    exact Nat.cast_le.mp ((first a ha).trans (indicator_sum_le_successRoots_card G B a k I zs)))
  refine ⟨lo,hi,len,roots,typed.imp ?_,sep⟩
  intro a u hu
  obtain ⟨j,hj,hit,head⟩ := (mem_filter.mp hu).2
  obtain ⟨v,w,tail,hv,_,idx,raw,keep⟩ := hit.retained
  obtain rfl := Option.some.inj (hv.symm.trans head)
  have bound := earlyRoom j hj
  have budget := w.length_bound
  have room : j+k+w.short.support.length ≤ erasedStop zs m T+1 := by rw [w.short.length_support]; omega
  obtain ⟨l,r,path,avoid⟩ := keep (erasedStop zs m T+1-(j+k+w.short.support.length))
  rw [Nat.add_sub_of_le room] at path
  exact ⟨j,hj,w,tail,l,r,hv,idx,raw,path,avoid⟩

noncomputable def repeatedRequests (S : Finset ℕ) (q : ℕ) : List ℕ :=
  S.toList.flatMap (fun s ↦ List.replicate q s)

theorem repeatedRequests_length (S : Finset ℕ) (q : ℕ) :
    (repeatedRequests S q).length = S.card*q := by
  unfold repeatedRequests
  have aux (xs : List ℕ) : (xs.flatMap (fun s ↦ List.replicate q s)).length = xs.length*q := by
    induction xs with
    | nil => simp
    | cons s xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [aux]

theorem repeatedRequests_count (S : Finset ℕ) (q s : ℕ) :
    (repeatedRequests S q).count s = if s ∈ S then q else 0 := by
  have aux (xs : List ℕ) : (xs.flatMap (fun a ↦ List.replicate q a)).count s = xs.count s*q := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases e : a = s <;> simp [e,ih,List.count_replicate,Nat.add_mul,Nat.add_comm,Ne.symm]
  simp [repeatedRequests,aux,S.nodup_toList.count]

theorem repeatedRequests_mem (S : Finset ℕ) (q s : ℕ) (h : s ∈ repeatedRequests S q) : s ∈ S := by
  by_contra no
  have cnt := List.count_pos_iff.mpr h
  rw [repeatedRequests_count,if_neg no] at cnt
  omega

theorem exists_density_multiplier {ε : ℝ} (ep : 0 < ε) :
    ∃ A : ℕ,0 < A ∧ 8 ≤ ε*A := by
  obtain ⟨A,hA⟩ := exists_nat_gt (8/ε)
  refine ⟨A+1,by omega,?_⟩
  have h := (div_lt_iff₀ ep).mp hA
  push_cast
  linarith

/-- Numerical input to the packing theorem for Q(L+1) requests per
increment. The same density multiplier sets the horizon 8AP. -/
theorem repeatedRequests_budget {ε : ℝ} (ep : 0 < ε) {A D B L P Q m : ℕ}
    (density : 8 ≤ ε*A) (S I J : Finset ℕ) (pbig : 0 < P) (target : m ≤ P)
    (ei : A*(S.card*Q*rootedBallBound D (B+B))*(L+1) ≤ I.card) (lj : A*P ≤ J.card) :
    (((repeatedRequests S (Q*(L+1))).length*rootedBallBound D (B+B) : ℕ) : ℝ) ≤ ε*I.card/4 ∧
      (m+1 : ℝ) ≤ ε*J.card/4 := by
  rw [repeatedRequests_length]
  have early : A*(S.card*(Q*(L+1))*rootedBallBound D (B+B)) ≤ I.card := by
    convert ei using 1; ring
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr early : (_:ℝ) ≤ _) ep.le
  have l := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lj : (_:ℝ) ≤ _) ep.le
  have d := mul_le_mul_of_nonneg_right density (Nat.cast_nonneg (S.card*(Q*(L+1))*rootedBallBound D (B+B)) : (0:ℝ) ≤ _)
  have d' := mul_le_mul_of_nonneg_right density (Nat.cast_nonneg P : (0:ℝ) ≤ _)
  have pp : (1:ℝ) ≤ P := by exact_mod_cast pbig
  have mm : (m:ℝ) ≤ P := by exact_mod_cast target
  constructor
  · let X := S.card*(Q*(L+1))*rootedBallBound D (B+B)
    change (X:ℝ) ≤ _
    change ε*((A*X : ℕ) : ℝ) ≤ _ at e
    change 8*(X:ℝ) ≤ ε*A*X at d
    rw [Nat.cast_mul] at e
    nlinarith only [e,d,Nat.cast_nonneg X (α := ℝ)]
  · push_cast at l
    nlinarith only [l,d',pp,mm]

def PackedStopped (zs : List V) (I : Finset ℕ) (B k m T : ℕ) (requests : List ℕ) : Prop :=
  let t := erasedStop zs m T
  let path := chronologicalErase (zs.take (t+1))
  m ≤ t ∧ t ≤ T ∧ path.length = m+1 ∧ ∃ roots : List V,
    List.Forall₂ (TimedRetained G zs path I B k) requests roots ∧
    roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v)

theorem closingSample_packed {D B k m T L N P Q A : ℕ} {ε : ℝ} (S I J : Finset ℕ)
    (ne : S.Nonempty) (ep : 0 < ε) (density : 8 ≤ ε*A) (cap : ∀ u,G.degree u ≤ D)
    (sample : ClosingSample V)
    (good : ¬closingBad G m T L B N (periodShortfall G B k ε S {I,J}) sample)
    (pbig : 0 < P) (target : m ≤ P)
    (earlyRoom : ∀ j ∈ I,j+k+B ≤ m) (lateRoom : ∀ j ∈ J,j+k+B ≤ T)
    (ei : A*(S.card*Q*rootedBallBound D (B+B))*(L+1) ≤ I.card) (lj : A*P ≤ J.card) :
    ∀ zs ∈ [sample.first,sample.second,sample.third],
      PackedStopped G zs I B k m T (repeatedRequests S (Q*(L+1))) := by
  obtain ⟨early,late⟩ := repeatedRequests_budget ep density S I J pbig target ei lj
  intro zs hz
  apply timedPacking_of_period_counts G S ne cap I J zs _ _ (repeatedRequests_mem S _) earlyRoom lateRoom early late
  intro fail
  apply good
  apply Or.inl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact Or.inl fail
  · exact Or.inr (Or.inl fail)
  · exact Or.inr (Or.inr fail)

end Erdos64.ExpanderExactCycles
