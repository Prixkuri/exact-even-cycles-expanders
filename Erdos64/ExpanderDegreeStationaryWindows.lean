import Erdos64.ExpanderDegreeReroot
import Erdos64.ExpanderArcOccurrences

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles Finset Filter Topology
open scoped Classical
open private walkWeight_splice from Erdos64.ExpanderWalkWindows
open private sum_words_split weight_cons_walk walkMean_start followArc_event from Erdos64.ExpanderArcOccurrences
open private walkMean_scale twoWalkMean_mono walkMean_const walkMean_sum from Erdos64.ExpanderWalkWindows

private theorem reverse_weight_balance {V : Type*} {π : V → ℝ} {K : Matrix V V ℝ}
    (bal : Balanced π K) (u : V) (xs : List V) :
    π ((u :: xs).getLast?.getD u) * walkWeight K (xs.reverse ++ [u]) =
      π u * walkWeight K (u :: xs) := by
  induction xs generalizing u with
  | nil => simp [walkWeight]
  | cons v xs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,
      walkWeight_splice K xs.reverse [u] v]
    rw [show walkWeight K [v,u] = K v u by simp [walkWeight]]
    change π ((v :: xs).getLast?.getD u) * (walkWeight K (xs.reverse ++ [v]) * K v u) =
      π u * (K u v * walkWeight K (v :: xs))
    have ends : (v :: xs).getLast?.getD u = (v :: xs).getLast?.getD v := by
      rw [List.getLast?_cons]
      cases xs.getLast? <;> rfl
    rw [ends,← mul_assoc,ih]
    calc
      _ = (π v * K v u) * walkWeight K (v :: xs) := by ring
      _ = _ := by rw [← bal u v]; ring

/-- Expected payoff for a finite trajectory started from the distribution π. -/
noncomputable def weightedTraceMean {V : Type*} [Fintype V] (π : V → ℝ)
    (K : Matrix V V ℝ) (N : ℕ) (F : List V → ℝ) : ℝ :=
  ∑ u, π u * walkMean K N u F

/-- Detailed balance is exactly the identity needed to split a stationary
trajectory at a deterministic time into two independent conditional walks. -/
theorem weightedTraceMean_cut {V : Type*} [Fintype V] (π : V → ℝ)
    (K : Matrix V V ℝ) (bal : Balanced π K) (n m : ℕ) (F : List V → ℝ) :
    weightedTraceMean π K (n+m) F =
      ∑ u, π u * twoWalkMean K n m u u (fun xs ys ↦ F (xs.tail.reverse ++ ys)) := by
  classical
  have words : weightedTraceMean π K (n+m) F =
      ∑ z : Fin (n+m+1) → V, (List.ofFn z).head?.elim 0 π *
        walkWeight K (List.ofFn z) * F (List.ofFn z) := by
    unfold weightedTraceMean
    simp_rw [walkMean_eq_sum_weight,mul_sum,mul_assoc]
    rw [← (Fin.consEquiv (fun _ : Fin (n+m+1) ↦ V)).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro tail _
    simp [Fin.consEquiv,List.ofFn_succ]
  rw [words,sum_words_split n m (fun zs ↦ zs.head?.elim 0 π * walkWeight K zs * F zs),sum_comm]
  apply sum_congr rfl
  intro u _
  unfold twoWalkMean
  rw [walkMean_eq_sum_weight]
  simp_rw [walkMean_eq_sum_weight K m u,mul_sum]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  have head : ((List.ofFn l).reverse ++ u :: List.ofFn r).head?.elim 0 π =
      π ((u :: List.ofFn l).getLast?.getD u) := by
    cases h : (List.ofFn l).getLast? with
    | none =>
      have hnil : List.ofFn l = [] := List.getLast?_eq_none_iff.mp h
      simp [hnil]
    | some v =>
      rw [List.head?_append,List.head?_reverse,h]
      have last : (u :: List.ofFn l).getLast? = some v := by
        rw [List.getLast?_cons]
        simp [h]
      simp [last]
  rw [head,walkWeight_splice]
  have eq : π ((u :: List.ofFn l).getLast?.getD u) * walkWeight K ((List.ofFn l).reverse ++ [u]) =
      π u * walkWeight K (u :: List.ofFn l) := reverse_weight_balance bal u (List.ofFn l)
  rw [← mul_assoc,eq]
  simp [mul_assoc]

theorem halfEscapeMass_eq_twoWalkMean {V : Type} [Fintype V] (G : SimpleGraph V)
    (pos : ∀ v, 0 < G.degree v) (A : Finset V) (u v : V) {k n m : ℕ}
    (hn : k ≤ n) (hm : k ≤ m) :
    halfEscapeMass G A u v k =
      twoWalkMean (halfLazy G) n m u v
        (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys)) := by
  have outside (x y : V) (h : y ∉ lazySuccessors G x) : localHalfLazy G x y = 0 := by
    have h' : y ≠ x ∧ ¬ G.Adj x y := by simpa [lazySuccessors] using h
    simp [localHalfLazy,h'.1.symm,h'.2]
  have eq : localHalfLazy G = halfLazy G := by
    ext x y
    simp only [localHalfLazy,halfLazy]
  simp only [halfEscapeMass,localWalkMean_eq_walkMean _ _ outside]
  rw [eq]
  change twoWalkMean (halfLazy G) k k u v _ = _
  rw [arcWindowMean_eq_truncated _ (fun w ↦ halfLazy_row G w (pos w)) A u v
    (le_refl k) (le_refl k),
    arcWindowMean_eq_truncated _ (fun w ↦ halfLazy_row G w (pos w)) A u v hn hm]

/-- The occurrence keeps the same locally degree-bounded component in the
window test and in its later extension to the whole trajectory. -/
def HalfArcOccurrence {V : Type} [Fintype V] (G : SimpleGraph V)
    (B D s k : ℕ) (u : V) (xs ys : List V) : Prop :=
  (∀ z, G.edist u z ≤ ((2*B : ℕ) : ENat) → G.degree z ≤ D) ∧
  ∃ (A : Finset V) (v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length+s ∧
    p.length+q.length ≤ B ∧ A.card ≤ B ∧ (∀ z ∈ A, G.edist u z ≤ ((2*B : ℕ) : ENat)) ∧
    ∃ tail, ys.tail = p.support.tail ++ tail ∧ ArcWindowSafe A k xs (v :: tail)

def HalfArcAtTime {V : Type} [Fintype V] (G : SimpleGraph V)
    (B D s k i : ℕ) (zs : List V) : Prop :=
  ∃ u, (zs.drop i).head? = some u ∧
    HalfArcOccurrence G B D s k u (zs.take (i+1)).reverse (zs.drop i)

theorem weightedTraceMean_halfArcAtTime {V : Type} [Fintype V] (G : SimpleGraph V)
    (pos : ∀ u, 0 < G.degree u) (B D s k n m : ℕ) :
    weightedTraceMean (degreeMass G) (halfLazy G) (n+m)
        (fun zs ↦ eventIndicator (HalfArcAtTime G B D s k n zs)) =
      ∑ u, degreeMass G u * twoWalkMean (halfLazy G) n m u u
        (fun xs ys ↦ eventIndicator (HalfArcOccurrence G B D s k u xs ys)) := by
  have cut (u : V) (l : Fin n → V) (r : List V) :
      HalfArcAtTime G B D s k n ((List.ofFn l).reverse ++ u :: r) ↔
        HalfArcOccurrence G B D s k u (u :: List.ofFn l) (u :: r) := by
    have len : (List.ofFn l).reverse.length = n := by simp
    have drop : ((List.ofFn l).reverse ++ u :: r).drop n = u :: r := by simp [len]
    have take : ((List.ofFn l).reverse ++ u :: r).take (n+1) =
        (List.ofFn l).reverse ++ [u] := by simp [List.take_append,len]
    simp [HalfArcAtTime,drop,take]
  rw [weightedTraceMean_cut _ _ (halfLazy_balanced G pos)]
  simp only [twoWalkMean,walkMean_eq_sum_weight,List.tail_cons,cut]

private theorem halfLazy_walkWeight_ge {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) {D : ℕ} (dpos : 0 < D)
    (cap : ∀ x ∈ p.support, G.degree x ≤ D) :
    (1 / (2 * (D : ℝ)))^p.length ≤ walkWeight (halfLazy G) p.support := by
  induction p with
  | nil => simp [walkWeight]
  | @cons u z v edge p ih =>
    rw [weight_cons_walk,Walk.length_cons,pow_succ']
    have root : (G.degree u : ℝ) ≤ D := by exact_mod_cast cap u (by simp)
    have pos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨z,(G.mem_neighborFinset u z).mpr edge⟩
    have step : 1/(2*(D : ℝ)) ≤ halfLazy G u z := by
      simp only [halfLazy,edge,if_true,edge.ne,if_false,zero_add]
      apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 2 * G.degree u by omega))
      linarith
    exact mul_le_mul step (ih (fun x hx ↦ cap x (by simp [hx]))) (by positivity)
      (halfLazy_nonneg G u z)

theorem HalfPortAt.occurrence_mass {V : Type} [Fintype V] {G : SimpleGraph V}
    {u : V} {B D s k : ℕ} (port : HalfPortAt G u B D s k)
    (pos : ∀ z, 0 < G.degree z) (n m : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    (1 / (2 * (D : ℝ)))^B / (B+1 : ℝ) ≤
      twoWalkMean (halfLazy G) n (B+m) u u
        (fun xs ys ↦ eventIndicator (HalfArcOccurrence G B D s k u xs ys)) := by
  classical
  obtain ⟨cap,A,v,p,q,hp,hq,sp,sq,len,size,card,rad,mass⟩ := port
  have dpos : 0 < D := (pos u).trans_le (cap u (by simp))
  have localCap (z) (hz : z ∈ p.support) : G.degree z ≤ D := cap z (rad z (sp z hz))
  let K := halfLazy G
  let t := B+m-p.length
  have ht : k ≤ t := by dsimp [t]; omega
  have horizon : B+m = p.length + t := by dsimp [t]; omega
  let F (xs rest : List V) := eventIndicator (ArcWindowSafe A k xs (v :: rest))
  have factor : twoWalkMean K n (B+m) u u
      (fun xs ys ↦ followArc (F xs) p.support.tail ys.tail) =
      walkWeight K p.support * twoWalkMean K n t u v
        (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys)) := by
    simp only [horizon,twoWalkMean,walkMean_followArc,walkMean_scale]
    congr 1
    apply congrArg (walkMean K n u)
    funext xs
    apply walkMean_start
    exact fun _ ↦ rfl
  have sub : twoWalkMean K n (B+m) u u (fun xs ys ↦ followArc (F xs) p.support.tail ys.tail) ≤
      twoWalkMean K n (B+m) u u
        (fun xs ys ↦ eventIndicator (HalfArcOccurrence G B D s k u xs ys)) := by
    apply twoWalkMean_mono K (halfLazy_nonneg G)
    intro xs ys _ _
    rw [show followArc (F xs) p.support.tail ys.tail = _ from followArc_event _ _ _]
    by_cases hit : ∃ tail, ys.tail = p.support.tail ++ tail ∧ ArcWindowSafe A k xs (v::tail)
    · have yes : HalfArcOccurrence G B D s k u xs ys :=
        ⟨cap,A,v,p,q,hp,hq,sp,sq,len,size,card,rad,hit⟩
      simp [eventIndicator,hit,yes]
    · simp [eventIndicator,hit]; split <;> norm_num
  rw [halfEscapeMass_eq_twoWalkMean G pos A u v hn ht] at mass
  rw [factor] at sub
  have d : (1:ℝ) ≤ D := by exact_mod_cast dpos
  have base : 1 / (2 * (D : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have low := halfLazy_walkWeight_ge G p dpos localCap
  rw [div_eq_mul_one_div]
  exact (mul_le_mul ((pow_le_pow_of_le_one (by positivity) base
    (by omega : p.length ≤ B)).trans low) mass (by positivity)
    ((pow_nonneg (by positivity) _).trans low)).trans sub

theorem weighted_occurrence_of_density {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (pos : ∀ z, 0 < G.degree z) {B D s k : ℕ} {δ : ℝ}
    (dense : δ ≤ ∑ u ∈ univ.filter (fun u ↦ HalfPortAt G u B D s k), degreeMass G u)
    (n m : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    δ * ((1 / (2 * (D : ℝ)))^B / (B+1 : ℝ)) ≤
      weightedTraceMean (degreeMass G) (halfLazy G) (n+(B+m))
        (fun zs ↦ eventIndicator (HalfArcAtTime G B D s k n zs)) := by
  classical
  let c := (1 / (2 * (D : ℝ)))^B / (B+1 : ℝ)
  let K := halfLazy G
  let F (u : V) := twoWalkMean K n (B+m) u u
    (fun xs ys ↦ eventIndicator (HalfArcOccurrence G B D s k u xs ys))
  have vp : 0 < volume G := sum_pos (fun w _ ↦ by exact_mod_cast pos w) univ_nonempty
  have nonneg (u : V) : 0 ≤ F u := by
    have hz : twoWalkMean K n (B+m) u u (fun _ _ ↦ (0:ℝ)) = 0 := by
      simp [twoWalkMean,walkMean_const K (fun w ↦ halfLazy_row G w (pos w))]
    rw [← hz]
    apply twoWalkMean_mono K (halfLazy_nonneg G)
    intro xs ys _ _
    simp [eventIndicator]; split <;> norm_num
  have compare : ∑ u, (if HalfPortAt G u B D s k then degreeMass G u else 0) * c ≤
      ∑ u, degreeMass G u * F u := by
    apply sum_le_sum
    intro u _
    have nn : 0 ≤ degreeMass G u := div_nonneg (Nat.cast_nonneg _) vp.le
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left (h.occurrence_mass pos n m hn hm) nn
    · simpa using mul_nonneg nn (nonneg u)
  rw [← sum_mul,← sum_filter] at compare
  rw [weightedTraceMean_halfArcAtTime G pos]
  exact (mul_le_mul_of_nonneg_right dense (by positivity)).trans compare

theorem weightedTraceMean_sum {V ι : Type*} [Fintype V] (π : V → ℝ) (K : Matrix V V ℝ)
    (N : ℕ) (I : Finset ι) (F : ι → List V → ℝ) :
    weightedTraceMean π K N (fun zs ↦ ∑ j ∈ I,F j zs) =
      ∑ j ∈ I, weightedTraceMean π K N (F j) := by
  simp only [weightedTraceMean,walkMean_sum,mul_sum]
  exact sum_comm

noncomputable def halfArcOccurrenceCount {V : Type} [Fintype V] (G : SimpleGraph V)
    (B D s k : ℕ) (I : Finset ℕ) (zs : List V) : ℝ :=
  ∑ j ∈ I, eventIndicator (HalfArcAtTime G B D s k j zs)

theorem exists_degree_linear_expected_occurrences {α A η h : ℝ} {m : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B D : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, ∀ (N : ℕ) (I : Finset ℕ), (∀ j ∈ I, k ≤ j ∧ j+B+k ≤ N) →
          ε * I.card ≤ weightedTraceMean (degreeMass (H (f i))) (halfLazy (H (f i))) N
            (halfArcOccurrenceCount (H (f i)) B D s k I) := by
  obtain ⟨f,S,B,D,δ,hf,ne,gcd,spos,dp,lower⟩ :=
    exists_degree_dense_half_ports ha hl he hp H mind mom dense orders conn deleted expand
  have pos (i v) : 0 < (H i).degree v := (Nat.zero_lt_succ 2).trans_le (mind i v)
  have dpos : 0 < D := by
    obtain ⟨s,hs⟩ := ne
    obtain ⟨i,hi⟩ := (lower 0).exists
    have mass := hi s hs
    have somePort : (univ.filter (fun u ↦ HalfPortAt (H (f i)) u B D s 0)).Nonempty := by
      by_contra! h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at mass
      exact dp.not_ge mass
    obtain ⟨u,hu⟩ := somePort
    exact (pos _ u).trans_le ((mem_filter.mp hu).2.1 u (by simp))
  let ε := δ * ((1 / (2 * (D : ℝ)))^B / (B+1 : ℝ))
  refine ⟨f,S,B,D,ε,hf,ne,gcd,spos,by dsimp [ε]; positivity,fun k ↦ ?_⟩
  filter_upwards [lower k] with i hi
  intro s hs N I room
  unfold halfArcOccurrenceCount
  rw [weightedTraceMean_sum]
  calc
    ε * I.card = ∑ _ ∈ I, ε := by simp [mul_comm]
    _ ≤ _ := sum_le_sum (fun j hj ↦ by
      obtain ⟨left,right⟩ := room j hj
      have h := weighted_occurrence_of_density (H (f i)) (pos _) (hi s hs)
        j (N-(j+B)) left (by omega)
      have kernelEq : (@halfLazy _ _ (Classical.decEq _) (H (f i)) _) = halfLazy (H (f i)) := by
        rw [Subsingleton.elim (Classical.decEq (Fin (n (f i)))) (instDecidableEqFin (n (f i)))]
      rw [show j+(B+(N-(j+B))) = N by omega] at h
      change ε ≤ weightedTraceMean (degreeMass (H (f i)))
        (@halfLazy _ _ (Classical.decEq _) (H (f i)) _) N
        (fun zs ↦ eventIndicator (HalfArcAtTime (H (f i)) B D s k j zs)) at h
      rw [kernelEq] at h
      exact h)

end Erdos64.ExpanderDegreeMoments
