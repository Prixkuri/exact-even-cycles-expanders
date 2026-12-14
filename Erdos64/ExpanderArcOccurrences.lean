import Erdos64.ExpanderRandomPorts

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical

/-- Accept exactly the prescribed next vertices, then score the remaining
vertices of the forward trajectory. Both lists omit the initial vertex. -/
def followArc {V : Type*} [DecidableEq V] (f : List V → ℝ) : List V → List V → ℝ
  | [], ys => f ys
  | _ :: _, [] => 0
  | u :: us, v :: vs => if u = v then followArc f us vs else 0

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem walkMean_start (K : Matrix V V ℝ) (t : ℕ) (a : V) (f g : List V → ℝ)
    (eq : ∀ ys, f (a::ys) = g (a::ys)) : walkMean K t a f = walkMean K t a g := by
  simp only [walkMean_eq_sum_weight,eq]

omit [Fintype V] [DecidableEq V] in
private theorem weight_cons_walk {H : SimpleGraph V} (K : Matrix V V ℝ) {a b c : V}
    (edge : H.Adj a b) (p : H.Walk b c) :
    walkWeight K (p.cons edge).support = K a b * walkWeight K p.support := by
  rw [Walk.support_cons]
  conv_lhs => rw [p.support_eq_cons]
  change K a b * walkWeight K (b :: p.support.tail) = _
  rw [← p.support_eq_cons]

/-- In the forward Markov law, traversing a fixed arc has exactly its product
weight, including when the remaining walk has length zero. -/
theorem walkMean_followArc {H : SimpleGraph V} (K : Matrix V V ℝ) {a b : V}
    (p : H.Walk a b) (m : ℕ) (f : List V → ℝ) :
    walkMean K (p.length + m) a (fun ys ↦ followArc f p.support.tail ys.tail) =
      walkWeight K p.support * walkMean K m b (fun ys ↦ f ys.tail) := by
  induction p with
  | nil => simp [Walk.support_nil,followArc,walkWeight]
  | @cons a z b edge p ih =>
    rw [Walk.length_cons,Nat.add_right_comm,walkMean,weight_cons_walk]
    have step (v : V) : walkMean K (p.length + m) v
          (fun ys ↦ followArc f (p.cons edge).support.tail (a::ys).tail) =
        if z = v then walkMean K (p.length + m) v (fun ys ↦ followArc f p.support.tail ys.tail) else 0 := by
      by_cases eq : z = v
      · subst v
        rw [if_pos rfl]
        apply walkMean_start
        intro ys
        simp only [Walk.support_cons,List.tail_cons]
        conv_lhs => rw [p.support_eq_cons]
        simp [followArc]
      · rw [if_neg eq, walkMean_eq_sum_weight]
        apply sum_eq_zero
        intro r _
        simp only [Walk.support_cons,List.tail_cons]
        rw [p.support_eq_cons]
        simp [followArc,eq]
    simp_rw [step,mul_ite,mul_zero]
    rw [sum_ite_eq,if_pos (mem_univ _),ih,mul_assoc]

theorem lazy_walkWeight_support (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    {u v : V} (p : G.Walk u v) :
    walkWeight (lazyKernel G D) p.support = (1 / (2 * (D : ℝ)))^p.length := by
  induction p with
  | nil => simp [walkWeight]
  | cons e p ih =>
    rw [weight_cons_walk,ih,Walk.length_cons,pow_succ']
    simp [lazyKernel,e,e.ne]

omit [Fintype V] in
private theorem followArc_event (P : List V → Prop) (route ys : List V) :
    followArc (fun tail ↦ eventIndicator (P tail)) route ys =
      eventIndicator (∃ tail, ys = route ++ tail ∧ P tail) := by
  induction route generalizing ys with
  | nil => simp [followArc]
  | cons u r ih =>
    cases ys with
    | nil => simp [followArc,eventIndicator]
    | cons v vs =>
      by_cases eq : u = v
      · subst v; simp [followArc,ih]
      · simp [followArc,eq,Ne.symm eq,eventIndicator]

/-- The event on past and future traces based at the same time. The forward
trace must traverse the short arc before the right avoidance test starts. -/
def ArcOccurrence (G : SimpleGraph V) (B s k : ℕ) (u : V) (xs ys : List V) : Prop :=
  ∃ (A : Finset V) (v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length + s ∧
    p.length + q.length ≤ B ∧ A.card ≤ B ∧
    ∃ tail, ys.tail = p.support.tail ++ tail ∧ ArcWindowSafe A k xs (v :: tail)

open private walkMean_scale twoWalkMean_mono walkMean_const from Erdos64.ExpanderWalkWindows
open private lazyKernel_nonneg from Erdos64.ExpanderMixing

theorem FinitePortAt.occurrence_mass {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {D B s k : ℕ} (port : FinitePortAt G u D B s k)
    (pos : 0 < D) (cap : ∀ z, G.degree z ≤ D) (n m : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    (1 / (2 * (D : ℝ)))^B / (B+1 : ℝ) ≤
      twoWalkMean (lazyKernel G D) n (B+m) u u (fun xs ys ↦ eventIndicator (ArcOccurrence G B s k u xs ys)) := by
  classical
  obtain ⟨A,v,p,q,hp,hq,sp,sq,len,size,card,mass⟩ := port
  let K := lazyKernel G D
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
      twoWalkMean K n (B+m) u u (fun xs ys ↦ eventIndicator (ArcOccurrence G B s k u xs ys)) := by
    apply twoWalkMean_mono K (lazyKernel_nonneg G pos cap)
    intro xs ys _ _
    rw [show followArc (F xs) p.support.tail ys.tail = _ from followArc_event _ _ _]
    by_cases hit : ∃ tail, ys.tail = p.support.tail ++ tail ∧ ArcWindowSafe A k xs (v::tail)
    · have yes : ArcOccurrence G B s k u xs ys := ⟨A,v,p,q,hp,hq,sp,sq,len,size,card,hit⟩
      simp [eventIndicator,hit,yes]
    · simp [eventIndicator,hit]; split <;> norm_num
  rw [factor,show walkWeight K p.support = _ from lazy_walkWeight_support G D p] at sub
  have d : (1:ℝ) ≤ D := by exact_mod_cast pos
  have base : 1 / (2 * (D : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [div_eq_mul_one_div]
  exact (mul_le_mul (pow_le_pow_of_le_one (by positivity) base (by omega : p.length ≤ B))
    (mass n t hn ht) (by positivity) (by positivity)).trans sub

/-- The expectation of a score of the entire trace under a uniform initial
vertex. The sum runs over each word of length N+1 exactly once. -/
noncomputable def stationaryTraceMean (K : Matrix V V ℝ) (N : ℕ) (f : List V → ℝ) : ℝ :=
  (∑ z : Fin (N+1) → V, walkWeight K (List.ofFn z) * f (List.ofFn z)) / Fintype.card V

omit [DecidableEq V] in
private theorem sum_words_split (n m : ℕ) (F : List V → ℝ) :
    (∑ z : Fin (n+m+1) → V, F (List.ofFn z)) =
      ∑ l : Fin n → V, ∑ u : V, ∑ r : Fin m → V, F ((List.ofFn l).reverse ++ u :: List.ofFn r) := by
  classical
  let rev : (Fin n → V) ≃ (Fin n → V) := Fin.revPerm.arrowCongr (Equiv.refl V)
  have reversed (l : Fin n → V) : List.ofFn (rev l) = (List.ofFn l).reverse := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    rw [List.getElem_reverse]
    simp only [List.getElem_ofFn,List.length_ofFn]
    apply congrArg l
    apply Fin.ext
    simp [Fin.rev,Fin.revPerm]
    omega
  change (∑ z : Fin (n+(m+1)) → V, F (List.ofFn z)) = _
  refine ((Fin.appendEquiv (α := V) n (m+1)).sum_comp (fun z ↦ F (List.ofFn z))).symm.trans ?_
  rw [Fintype.sum_prod_type]
  rw [← rev.sum_comp]
  apply sum_congr rfl
  intro l _
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) ↦ V)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro r _
  change F (List.ofFn (Fin.append (rev l) (Fin.cons u r))) = _
  rw [List.ofFn_fin_append,reversed,List.ofFn_succ (f := Fin.cons u r)]
  simp

open private walkWeight_splice walkWeight_reverse from Erdos64.ExpanderWalkWindows

omit [DecidableEq V] in
/-- Cutting the same uniform stationary trace at time n gives independent
reversed past and forward future conditional on the common vertex. -/
theorem stationaryTraceMean_cut (K : Matrix V V ℝ) (symm : K.IsSymm) (n m : ℕ)
    (F : List V → ℝ) :
    stationaryTraceMean K (n+m) F =
      (∑ u, twoWalkMean K n m u u (fun xs ys ↦ F (xs.tail.reverse ++ ys))) / Fintype.card V := by
  unfold stationaryTraceMean
  rw [sum_words_split n m (fun zs ↦ walkWeight K zs * F zs)]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  unfold twoWalkMean
  rw [walkMean_eq_sum_weight]
  simp_rw [walkMean_eq_sum_weight K m u,mul_sum]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  rw [walkWeight_splice K _ _ u,← List.reverse_cons,walkWeight_reverse K symm]
  simp [mul_assoc]

def ArcAtTime (G : SimpleGraph V) (B s k i : ℕ) (zs : List V) : Prop :=
  ∃ u, (zs.drop i).head? = some u ∧
    ArcOccurrence G B s k u (zs.take (i+1)).reverse (zs.drop i)

omit [Fintype V] [DecidableEq V] in
private theorem cut_indicator (G : SimpleGraph V) (B s k n : ℕ) (u : V) (l : Fin n → V)
    (r : List V) : eventIndicator (ArcAtTime G B s k n ((List.ofFn l).reverse ++ u :: r)) =
      eventIndicator (ArcOccurrence G B s k u (u :: List.ofFn l) (u :: r)) := by
  have len : (List.ofFn l).reverse.length = n := by simp
  have drop : ((List.ofFn l).reverse ++ u :: r).drop n = u :: r := by
    simp [len]
  have take : ((List.ofFn l).reverse ++ u :: r).take (n+1) = (List.ofFn l).reverse ++ [u] := by
    simp [List.take_append,len]
  simp [ArcAtTime,drop,take]

theorem stationaryTraceMean_arcAtTime (G : SimpleGraph V) [DecidableRel G.Adj]
    (D B s k n m : ℕ) :
    stationaryTraceMean (lazyKernel G D) (n+m) (fun zs ↦ eventIndicator (ArcAtTime G B s k n zs)) =
      (∑ u, twoWalkMean (lazyKernel G D) n m u u
        (fun xs ys ↦ eventIndicator (ArcOccurrence G B s k u xs ys))) / Fintype.card V := by
  rw [stationaryTraceMean_cut _ (lazyKernel_symm G D)]
  congr 1
  apply sum_congr rfl
  intro u _
  unfold twoWalkMean
  simp only [walkMean_eq_sum_weight,List.tail_cons,cut_indicator]

/-- Uniform lower bound at an interior time, after paying both the probability
of the specified arc and the density of its possible starting vertices. -/
theorem stationary_occurrence_of_density [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D B s k : ℕ} (pos : 0 < D) (cap : ∀ z, G.degree z ≤ D) {δ : ℝ}
    (dense : δ * Fintype.card V ≤ ((univ.filter (fun u ↦ FinitePortAt G u D B s k)).card : ℝ))
    (n m : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    δ * ((1 / (2 * (D : ℝ)))^B / (B+1 : ℝ)) ≤ stationaryTraceMean (lazyKernel G D) (n+(B+m))
      (fun zs ↦ eventIndicator (ArcAtTime G B s k n zs)) := by
  classical
  let c := (1 / (2 * (D : ℝ)))^B / (B+1 : ℝ)
  let K := lazyKernel G D
  let F (u : V) := twoWalkMean K n (B+m) u u (fun xs ys ↦ eventIndicator (ArcOccurrence G B s k u xs ys))
  have nonneg (u) : 0 ≤ F u := by
    have hz : twoWalkMean K n (B+m) u u (fun _ _ ↦ (0:ℝ)) = 0 := by
      simp [twoWalkMean,walkMean_const K (lazyKernel_row G D)]
    rw [← hz]
    apply twoWalkMean_mono K (lazyKernel_nonneg G pos cap)
    intro xs ys _ _
    simp [eventIndicator]; split <;> norm_num
  have summed : ∑ u, (if FinitePortAt G u D B s k then c else 0) ≤ ∑ u, F u := by
    apply sum_le_sum
    intro u _
    split
    · rename_i h
      exact h.occurrence_mass pos cap n m hn hm
    · exact nonneg u
  rw [← sum_filter,sum_const,nsmul_eq_mul] at summed
  rw [stationaryTraceMean_arcAtTime,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  change δ * c * _ ≤ _
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right dense (by dsimp [c]; positivity)).trans summed

theorem exists_positive_arc_occurrence {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hpos : 0 < h) (ηpos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, ∀ a b, k ≤ a → k ≤ b →
          ε ≤ stationaryTraceMean (lazyKernel (H (f i)) D) (a+(B+b))
            (fun zs ↦ eventIndicator (ArcAtTime (H (f i)) B s k a zs)) := by
  classical
  obtain ⟨f,S,B,δ,mono,ne,gcd,spos,pos,all⟩ := exists_dense_finite_ports H hpos ηpos orders eligible
  have dpos : 0 < D := by
    have bound := (eligible 0).2.2.2.1 (Classical.arbitrary (Fin (n 0)))
    omega
  refine ⟨f,S,B,δ * ((1 / (2 * (D : ℝ)))^B / (B+1 : ℝ)),mono,ne,gcd,spos,mul_pos pos (by positivity),fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro s hs a b ha hb
  have cap (z) : (H (f i)).degree z ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact ((eligible (f i)).2.2.2.1 z).2
  exact stationary_occurrence_of_density _ dpos cap (by simpa using hi s hs) a b ha hb

/-- Count actual occurrences in a prescribed set of times on a single trace. -/
noncomputable def arcOccurrenceCount (G : SimpleGraph V) (B s k : ℕ) (I : Finset ℕ)
    (zs : List V) : ℝ := ∑ j ∈ I, eventIndicator (ArcAtTime G B s k j zs)

omit [DecidableEq V] in
theorem stationaryTraceMean_sum {ι : Type*} (K : Matrix V V ℝ) (N : ℕ)
    (I : Finset ι) (F : ι → List V → ℝ) :
    stationaryTraceMean K N (fun zs ↦ ∑ j ∈ I,F j zs) = ∑ j ∈ I,stationaryTraceMean K N (F j) := by
  unfold stationaryTraceMean
  simp_rw [mul_sum]
  rw [sum_comm,Finset.sum_div]

/-- One subsequence and one positive frequency lower bound for counts of every
increment, on any early or late time set with enough space on both sides. -/
theorem exists_linear_expected_occurrences {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hpos : 0 < h) (ηpos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ s ∈ S, ∀ (N : ℕ) (I : Finset ℕ), (∀ j ∈ I, k ≤ j ∧ j+B+k ≤ N) →
          ε * I.card ≤ stationaryTraceMean (lazyKernel (H (f i)) D) N
            (arcOccurrenceCount (H (f i)) B s k I) := by
  obtain ⟨f,S,B,ε,mono,ne,gcd,spos,pos,all⟩ := exists_positive_arc_occurrence H hpos ηpos orders eligible
  refine ⟨f,S,B,ε,mono,ne,gcd,spos,pos,fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro s hs N I room
  unfold arcOccurrenceCount
  rw [stationaryTraceMean_sum]
  calc
    ε * I.card = ∑ _ ∈ I, ε := by simp [mul_comm]
    _ ≤ _ := sum_le_sum (fun j hj ↦ by
      obtain ⟨left,right⟩ := room j hj
      have h := hi s hs j (N-(j+B)) left (by omega)
      rwa [show j+(B+(N-(j+B))) = N by omega] at h)

/-- The same witness supplied by endpoint density survives chronological erasure
in every subsequent prefix, with the explicit loss from visits after time k. -/
theorem FinitePortAt.retained_mass [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {D B s k : ℕ} {h : ℝ} (port : FinitePortAt G u D B s k)
    (pos : 0 < D) (hpos : 0 < h) (cap : ∀ z, G.degree z ≤ D)
    (expands : ∀ F : Finset V, 2 * F.card ≤ Fintype.card V →
      h * (F.card : ℝ) ≤ (cutEdges G (F : Set V)).ncard) :
    ∃ (A : Finset V) (v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
      (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length + s ∧
      p.length + q.length ≤ B ∧ A.card ≤ B ∧ ∀ n m L, k ≤ n → k ≤ m → n+1 ≤ L → m+1 ≤ L →
      let ρ := mixingRate D h
      let loss := 2 * (B : ℝ) * ((L : ℝ)/Fintype.card V + ρ^(k+1)/(1-ρ)) +
        ((L : ℝ)^2/Fintype.card V + 2 * (ρ^(k+1)/(1-ρ)) * (1/(1-ρ)))
      1 / ((B : ℝ)+1) - loss ≤ twoWalkMean (lazyKernel G D) n m u v (fun xs ys ↦
        eventIndicator (∀ suffix : List V, suffix.IsPrefix ys.tail →
          ∃ l r : List V, chronologicalErase (xs.tail.reverse ++ p.support ++ suffix) = l ++ p.support ++ r ∧
          (l ++ p.support ++ r).Nodup ∧ (l ++ p.support ++ r).IsChain G.Adj ∧ ∀ z ∈ l ++ r, z ∉ A)) := by
  obtain ⟨A,v,p,q,hp,hq,sp,sq,len,size,card,mass⟩ := port
  refine ⟨A,v,p,q,hp,hq,sp,sq,len,size,card,fun n m L hn hm left right ↦ ?_⟩
  dsimp only
  have step := lazy_arc_window_mass_le_retained_add G pos hpos cap expands A k n m L left right p hp sp
  dsimp only at step
  have bounds := mixingRate_pos_lt_one pos hpos
  have nr : 0 ≤ (L : ℝ)/Fintype.card V + (mixingRate D h)^(k+1)/(1-mixingRate D h) := by
    have := sub_pos.mpr bounds.2
    have := bounds.1
    positivity
  have enlarge := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card : (A.card : ℝ) ≤ B) (by norm_num : (0:ℝ) ≤ 2)) nr
  linarith [mass n m hn hm]

end Erdos64.ExpanderExactCycles
