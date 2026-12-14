import Erdos64.ExpanderWindowCovariance

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset Filter Topology
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- One pair of alternatives chosen before sampling the trajectory. -/
structure ArcWitness (G : SimpleGraph V) (u : V) (B s : ℕ) where
  region : Finset V
  tip : V
  short : G.Walk u tip
  long : G.Walk u tip
  short_path : short.IsPath
  long_path : long.IsPath
  short_inside : ∀ z ∈ short.support,z ∈ region
  long_inside : ∀ z ∈ long.support,z ∈ region
  difference : long.length = short.length+s
  length_bound : short.length+long.length ≤ B
  card_bound : region.card ≤ B

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def ArcWitness.good {u : V} {B s : ℕ} (a : ArcWitness G u B s) (D k : ℕ) : Prop :=
  ∀ n m,k ≤ n → k ≤ m → 1/((B:ℝ)+1) ≤ twoWalkMean (lazyKernel G D) n m u a.tip
    (fun xs ys ↦ eventIndicator (ArcWindowSafe a.region k xs ys))

private theorem witness_of_port {D B s k : ℕ} {u : V} (port : FinitePortAt G u D B s k) :
    ∃ a : ArcWitness G u B s,a.good D k := by
  obtain ⟨A,v,p,q,hp,hq,sp,sq,len,size,card,mass⟩ := port
  exact ⟨⟨A,v,p,q,hp,hq,sp,sq,len,size,card⟩,mass⟩

noncomputable def selectedArc (G : SimpleGraph V) [DecidableRel G.Adj] (D B s k : ℕ) (u : V) :
    Option (ArcWitness G u B s) :=
  if h : FinitePortAt G u D B s k then some (witness_of_port h).choose else none

/-- This test uses the same preselected arc for the truncated and full
avoidance tests. A missing witness contributes zero. -/
def witnessEvent {B s : ℕ} {u : V} (a : Option (ArcWitness G u B s))
    (safe : Finset V → List V → List V → Prop) (xs ys : List V) : Prop :=
  ∃ arc, a = some arc ∧ ∃ tail, ys.tail = arc.short.support.tail ++ tail ∧ safe arc.region xs (arc.tip :: tail)

def selectedAt {B s : ℕ} (sel : ∀ u,Option (ArcWitness G u B s))
    (safe : Finset V → List V → List V → Prop) (i : ℕ) (zs : List V) : Prop :=
  ∃ u, (zs.drop i).head? = some u ∧ witnessEvent (sel u) safe (zs.take (i+1)).reverse (zs.drop i)

open private walkMean_start followArc_event from Erdos64.ExpanderArcOccurrences
open private lazyKernel_nonneg from Erdos64.ExpanderMixing
open private walkMean_scale walkMean_const from Erdos64.ExpanderWalkWindows

omit [DecidableRel G.Adj] in
/-- Unconditional mass of actually following the chosen short route and
then passing any test on the two remaining segments. -/
theorem witnessEvent_mass {B s : ℕ} {u : V} (a : ArcWitness G u B s)
    (K : Matrix V V ℝ) (safe : Finset V → List V → List V → Prop) (n m : ℕ) :
    twoWalkMean K n (a.short.length+m) u u (fun xs ys ↦ eventIndicator (witnessEvent (some a) safe xs ys)) =
      walkWeight K a.short.support * twoWalkMean K n m u a.tip (fun xs ys ↦ eventIndicator (safe a.region xs ys)) := by
  classical
  have eq (xs ys : List V) : eventIndicator (witnessEvent (some a) safe xs ys) =
      followArc (fun tail ↦ eventIndicator (safe a.region xs (a.tip :: tail))) a.short.support.tail ys.tail := by
    rw [followArc_event]
    simp [witnessEvent]
  simp only [twoWalkMean,eq,walkMean_followArc,walkMean_scale]
  congr 1
  apply congrArg (walkMean K n u)
  funext xs
  apply walkMean_start
  exact fun _ ↦ rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem stationary_selectedAt {B s : ℕ} (sel : ∀ u,Option (ArcWitness G u B s)) (K : Matrix V V ℝ)
    (symm : K.IsSymm) (safe : Finset V → List V → List V → Prop) (n m : ℕ) :
    stationaryTraceMean K (n+m) (fun zs ↦ eventIndicator (selectedAt sel safe n zs)) =
      (∑ u,twoWalkMean K n m u u (fun xs ys ↦ eventIndicator (witnessEvent (sel u) safe xs ys))) /
        Fintype.card V := by
  rw [stationaryTraceMean_cut _ symm]
  congr 1
  apply sum_congr rfl
  intro u _
  unfold twoWalkMean
  simp only [walkMean_eq_sum_weight,List.tail_cons]
  apply sum_congr rfl
  intro l _
  congr 1
  apply sum_congr rfl
  intro r _
  have len : (List.ofFn l).reverse.length = n := by simp
  have take : ((List.ofFn l).reverse ++ u :: List.ofFn r).take (n+1) =
      (List.ofFn l).reverse ++ [u] := by simp [List.take_append,len]
  have drop : ((List.ofFn l).reverse ++ u :: List.ofFn r).drop n = u :: List.ofFn r := by simp [len]
  simp [selectedAt,take,drop]

/-- Explicit loss from late returns to the region and late meetings of the
two tails, for at most L time indices per tail and at most B region vertices. -/
noncomputable def lateError (ρ : ℝ) (B L n k : ℕ) : ℝ :=
  2 * B * ((L:ℝ)/n + ρ^(k+1)/(1-ρ)) + ((L:ℝ)^2/n + 2*(ρ^(k+1)/(1-ρ))*(1/(1-ρ)))

private theorem error_nonneg {ρ : ℝ} (pos : 0 ≤ ρ) (lt : ρ < 1) (B L n k : ℕ) :
    0 ≤ lateError ρ B L n k := by unfold lateError; have := sub_pos.mpr lt; positivity

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem twoWalkMean_missing (K : Matrix V V ℝ) (row : ∀ u,∑ v,K u v = 1)
    (u : V) (B s n m : ℕ) (safe : Finset V → List V → List V → Prop) :
    twoWalkMean K n m u u (fun xs ys ↦ eventIndicator
      (witnessEvent (G := G) (u := u) (B := B) (s := s) none safe xs ys)) = 0 := by
  simp [witnessEvent,eventIndicator,twoWalkMean,walkMean_const K row]

/-- Compare a short window around the chosen arc with full avoidance along
the actual longer path. The bound is uniform in the choice of the witnesses. -/
theorem stationary_selected_window_le_full_of_bound [Nonempty V] {D B s k : ℕ} {E : ℝ}
    (dp : 0 < D) (nn : 0 ≤ E)
    (sel : ∀ u,Option (ArcWitness G u B s)) (n m : ℕ)
    (ln : k ≤ n) (rm : k ≤ m)
    (loss : ∀ A : Finset V, A.card ≤ B → ∀ t ≤ B+m, ∀ u v,
      twoWalkMean (lazyKernel G D) n t u v (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys)) ≤
        twoWalkMean (lazyKernel G D) n t u v (fun xs ys ↦ eventIndicator (ArcSafe A xs ys)) + E) :
    stationaryTraceMean (lazyKernel G D) (k+(B+k))
      (fun zs ↦ eventIndicator (selectedAt sel (fun A ↦ ArcWindowSafe A k) k zs)) ≤
    stationaryTraceMean (lazyKernel G D) (n+(B+m)) (fun zs ↦ eventIndicator (selectedAt sel ArcSafe n zs)) +
      E := by
  let K := lazyKernel G D
  rw [stationary_selectedAt _ _ (lazyKernel_symm G D),stationary_selectedAt _ _ (lazyKernel_symm G D)]
  have localBound (u : V) :
      twoWalkMean K k (B+k) u u (fun xs ys ↦ eventIndicator (witnessEvent (sel u) (fun A ↦ ArcWindowSafe A k) xs ys)) ≤
        twoWalkMean K n (B+m) u u (fun xs ys ↦ eventIndicator (witnessEvent (sel u) ArcSafe xs ys)) + E := by
    cases eq : sel u with
    | none => simpa only [twoWalkMean_missing K (lazyKernel_row G D),zero_add] using nn
    | some a =>
      let t := B+m-a.short.length
      let b := B+k-a.short.length
      have size := a.length_bound
      have eq₁ : B+k = a.short.length+b := by dsimp [b]; omega
      have eq₂ : B+m = a.short.length+t := by dsimp [t]; omega
      rw [eq₁,eq₂,witnessEvent_mass,witnessEvent_mass]
      have win := arcWindowMean_eq_truncated K (lazyKernel_row G D) a.region u a.tip
        (k := k) (n := k) (m := b) le_rfl (by dsimp [b]; omega)
      have win' := arcWindowMean_eq_truncated K (lazyKernel_row G D) a.region u a.tip
        (k := k) (n := n) (m := t) ln (by dsimp [t]; omega)
      rw [win.trans win'.symm]
      have leLoss := loss a.region a.card_bound t (by dsimp [t]; omega) u a.tip
      have dn : (1:ℝ) ≤ D := by exact_mod_cast dp
      have base : 1/(2*(D:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have wt : walkWeight K a.short.support ≤ 1 := by
        rw [lazy_walkWeight_support]; exact pow_le_one₀ (by positivity) base
      have wn : 0 ≤ walkWeight K a.short.support := by rw [lazy_walkWeight_support]; positivity
      have step := mul_le_mul_of_nonneg_left leLoss wn
      have err : walkWeight K a.short.support * E ≤ E := mul_le_of_le_one_left nn wt
      apply le_trans step
      rw [mul_add]
      apply add_le_add_left
      exact err
  have summed := sum_le_sum (s := (univ : Finset V)) (fun u _ ↦ localBound u)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at summed
  have cp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ cp).mpr
  rw [add_mul,div_mul_cancel₀ _ cp.ne',mul_comm E]
  exact summed

theorem stationary_selected_window_le_full [Nonempty V] {D B s k : ℕ} {h : ℝ}
    (dp : 0 < D) (hp : 0 < h) (cap : ∀ z,G.degree z ≤ D)
    (expands : ∀ T : Finset V,2*T.card ≤ Fintype.card V → h*(T.card:ℝ) ≤ (cutEdges G (T:Set V)).ncard)
    (sel : ∀ u,Option (ArcWitness G u B s)) (n m L : ℕ)
    (ln : k ≤ n) (rm : k ≤ m) (nl : n+1 ≤ L) (ml : B+m+1 ≤ L) :
    stationaryTraceMean (lazyKernel G D) (k+(B+k))
      (fun zs ↦ eventIndicator (selectedAt sel (fun A ↦ ArcWindowSafe A k) k zs)) ≤
    stationaryTraceMean (lazyKernel G D) (n+(B+m)) (fun zs ↦ eventIndicator (selectedAt sel ArcSafe n zs)) +
      lateError (mixingRate D h) B L (Fintype.card V) k := by
  let K := lazyKernel G D
  let ρ := mixingRate D h
  have rate := mixingRate_pos_lt_one dp hp
  apply stationary_selected_window_le_full_of_bound dp
    (error_nonneg rate.1.le rate.2 B L (Fintype.card V) k) sel n m ln rm
  intro A card t bound u v
  have mix (j) (x y : V) : (K^j) x y ≤ 1/(Fintype.card V : ℝ)+ρ^j := by
    have hh := lazyKernel_pointwise_mixing G dp hp cap expands j x y
    linarith [(abs_le.mp hh).2]
  have loss := arc_window_mass_le_full_add K (lazyKernel_row G D) (lazyKernel_nonneg G dp cap)
    (lazyKernel_symm G D) ρ rate.1.le rate.2 mix A k n t L u v nl (by omega)
  have enlarge : (2*(A.card:ℝ)) * ((L:ℝ)/Fintype.card V + ρ^(k+1)/(1-ρ)) ≤
        (2*(B:ℝ)) * ((L:ℝ)/Fintype.card V + ρ^(k+1)/(1-ρ)) := by
    have := sub_pos.mpr rate.2
    have := rate.1
    gcongr
  apply loss.trans
  exact add_le_add_left (add_le_add_right enlarge _) _

omit [Fintype V] [DecidableEq V] in
private theorem safe_take (A : Finset V) {xs ys : List V} (h : ArcSafe A xs ys) (l r k : ℕ) :
    ArcWindowSafe A k (xs.take l) (ys.take r) := by
  have lift {as : List V} {i t : ℕ} {z : V} (hit : (as.take t)[i]? = some z) : as[i]? = some z := by
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    have it : i < t := (lt_of_lt_of_le lt (List.length_take_le _ _))
    rwa [List.getElem?_take_of_lt it] at hit
  exact ⟨fun _ _ pos _ hit ↦ h.1 _ _ pos (lift hit),fun _ _ pos _ hit ↦ h.2.1 _ _ pos (lift hit),
    fun b c z _ _ hit meet ↦ h.2.2 b c z (lift hit) (lift meet)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem selected_full_implies_window {B s k : ℕ} (sel : ∀ u,Option (ArcWitness G u B s))
    (j : ℕ) (zs : List V) (hit : selectedAt sel ArcSafe (j+k) zs) :
    selectedAt sel (fun A ↦ ArcWindowSafe A k) k (traceWindow j (k+(B+k)) zs) := by
  obtain ⟨u,head,a,chosen,tail,route,safe⟩ := hit
  have eq : zs.drop (j+k) = u :: (a.short.support.tail ++ tail) := by
    cases h : zs.drop (j+k) with
    | nil => simp [h] at head
    | cons z r => simpa [h] using (show z = u ∧ r = a.short.support.tail ++ tail from
        ⟨by simpa [h] using head,by simpa [h] using route⟩)
  have fullLen := congrArg List.length eq
  simp only [List.length_drop,List.length_cons] at fullLen
  have enough : j+k+1 ≤ zs.length := by omega
  let w := traceWindow j (k+(B+k)) zs
  have after : w.drop k = (u :: (a.short.support.tail ++ tail)).take (B+k+1) := by
    dsimp [w,traceWindow]
    rw [List.drop_take,List.drop_drop,eq]
    rw [show k+(B+k)+1-k = B+k+1 by omega,List.take_succ_cons]
  have before : (w.take (k+1)).reverse = ((zs.take (j+k+1)).reverse).take (k+1) := by
    rw [List.take_reverse,List.length_take,Nat.min_eq_left enough,List.drop_take]
    dsimp [w,traceWindow]
    rw [List.take_take]
    simp [show j+k+1-(k+1) = j by omega,show j+k+1-j = k+1 by omega]
  have len : a.short.support.tail.length ≤ B+k := by
    have := a.length_bound
    rw [List.length_tail,Walk.length_support]; omega
  change selectedAt sel _ k w
  refine ⟨u,by rw [after]; rfl,a,chosen,tail.take (B+k-a.short.support.tail.length),?_,?_⟩
  · rw [after,List.take_succ_cons,List.tail_cons,List.take_append,List.take_of_length_le len]
  · rw [before]
    exact safe_take a.region safe (k+1) (B+k-a.short.support.tail.length+1) k

open private stationary_mono stationary_const stationary_scale from Erdos64.ExpanderWindowCovariance

/-- Fixed choices at dense endpoints still give a positive short-window mean.
Choosing only one witness per vertex keeps the loss estimate uniform. -/
theorem selected_local_mass [Nonempty V] {D B s k : ℕ} (dp : 0 < D) {δ : ℝ}
    (dense : δ * Fintype.card V ≤ ((univ.filter (fun u ↦ FinitePortAt G u D B s k)).card : ℝ)) :
    δ*((1/(2*(D:ℝ)))^B/(B+1:ℝ)) ≤ stationaryTraceMean (lazyKernel G D) (k+(B+k))
      (fun zs ↦ eventIndicator (selectedAt (selectedArc G D B s k) (fun A ↦ ArcWindowSafe A k) k zs)) := by
  classical
  let K := lazyKernel G D
  let c := (1/(2*(D:ℝ)))^B/(B+1:ℝ)
  have one (u : V) : (if FinitePortAt G u D B s k then c else 0) ≤
      twoWalkMean K k (B+k) u u (fun xs ys ↦ eventIndicator
        (witnessEvent (selectedArc G D B s k u) (fun A ↦ ArcWindowSafe A k) xs ys)) := by
    by_cases p : FinitePortAt G u D B s k
    · let a := (witness_of_port p).choose
      have good : a.good D k := (witness_of_port p).choose_spec
      have hl := a.length_bound
      have eq : B+k = a.short.length+(B+k-a.short.length) := by omega
      rw [if_pos p,show selectedArc G D B s k u = some a from dif_pos p,eq,witnessEvent_mass,
        show walkWeight K a.short.support = _ from lazy_walkWeight_support G D a.short]
      have dn : (1:ℝ) ≤ D := by exact_mod_cast dp
      have base : 1/(2*(D:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      dsimp [c]
      rw [div_eq_mul_one_div]
      exact mul_le_mul (pow_le_pow_of_le_one (by positivity) base (by omega)) (good k _ le_rfl (by omega))
        (by positivity) (by positivity)
    · simp only [if_neg p,selectedArc,dif_neg p,twoWalkMean_missing K (lazyKernel_row G D),le_refl]
  have all := sum_le_sum (s := (univ : Finset V)) (fun u _ ↦ one u)
  rw [← sum_filter,sum_const,nsmul_eq_mul] at all
  rw [stationary_selectedAt _ _ (lazyKernel_symm G D),le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  change δ*c*_ ≤ _
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right dense (by dsimp [c]; positivity)).trans all

omit [DecidableEq V] in
private theorem stationary_sub (K : Matrix V V ℝ) (N : ℕ) (F J : List V → ℝ) :
    stationaryTraceMean K N (fun zs ↦ F zs-J zs) =
      stationaryTraceMean K N F - stationaryTraceMean K N J := by
  simp only [stationaryTraceMean,mul_sub,sum_sub_distrib,sub_div]

/-- For a fixed witness rule, full success is a subset of window success on
each path. Their count difference therefore bounds failure of the full count. -/
theorem selected_full_shortfall_of_bound [Nonempty V] {D B s k : ℕ} {h ε E : ℝ}
    (dp : 0 < D) (hp : 0 < h) (cap : ∀ z,G.degree z ≤ D)
    (expands : ∀ T : Finset V,2*T.card ≤ Fintype.card V → h*(T.card:ℝ) ≤ (cutEdges G (T:Set V)).ncard)
    (sel : ∀ u,Option (ArcWitness G u B s)) (ep : 0 < ε)
    (lower : ε ≤ stationaryTraceMean (lazyKernel G D) (k+(B+k))
      (fun zs ↦ eventIndicator (selectedAt sel (fun A ↦ ArcWindowSafe A k) k zs)))
    (N : ℕ) (I : Finset ℕ) (ine : I.Nonempty) (room : ∀ j ∈ I,j+(k+(B+k)) ≤ N)
    (nnE : 0 ≤ E)
    (loss : ∀ (j : ℕ), j ∈ I → ∀ A : Finset V, A.card ≤ B → ∀ t ≤ N-(j+k), ∀ u v,
      twoWalkMean (lazyKernel G D) (j+k) t u v
        (fun xs ys ↦ eventIndicator (ArcWindowSafe A k xs ys)) ≤
      twoWalkMean (lazyKernel G D) (j+k) t u v
        (fun xs ys ↦ eventIndicator (ArcSafe A xs ys)) + E) :
    let w := k+(B+k)
    stationaryTraceMean (lazyKernel G D) N (fun zs ↦ eventIndicator
      ((∑ j ∈ I,eventIndicator (selectedAt sel ArcSafe (j+k) zs)) < ε*I.card/4)) ≤
        (8*((w:ℝ) + 1/(1-mixingRate D h)))/(ε^2*I.card) + 4*E/ε := by
  let K := lazyKernel G D
  let w := k+(B+k)
  let F (zs : List V) := eventIndicator (selectedAt sel (fun A ↦ ArcWindowSafe A k) k zs)
  let W (j : ℕ) (zs : List V) := F (traceWindow j w zs)
  let Z (j : ℕ) (zs : List V) := eventIndicator (selectedAt sel ArcSafe (j+k) zs)
  let L (zs : List V) := ∑ j ∈ I, (W j zs-Z j zs)
  let m : ℝ := I.card
  have mp : 0 < m := by dsimp [m]; exact_mod_cast card_pos.mpr ine
  have divPos : 0 < ε*m/4 := by positivity
  have nn := lazyKernel_nonneg G dp cap
  have nonneg (zs : List V) : 0 ≤ L zs := by
    apply sum_nonneg
    intro j _
    by_cases hit : selectedAt sel ArcSafe (j+k) zs
    · simp [W,F,Z,w,eventIndicator,hit,selected_full_implies_window sel j zs hit]
    · simp only [Z,eventIndicator,if_neg hit,sub_zero]
      unfold W F eventIndicator; split <;> norm_num
  have lossAt (j) (hj : j ∈ I) : stationaryTraceMean K N (fun zs ↦ W j zs-Z j zs) ≤ E := by
    rw [stationary_sub]
    have eq := stationary_window K (lazyKernel_symm G D) (lazyKernel_row G D) (room j hj) F
    change stationaryTraceMean K N (fun zs ↦ F (traceWindow j w zs)) - _ ≤ _
    rw [eq,sub_le_iff_le_add']
    have r := room j hj
    have est := stationary_selected_window_le_full_of_bound dp nnE sel (j+k) (N-(j+k+B))
      (by omega : k ≤ j+k) (by omega : k ≤ N-(j+k+B))
      (fun A card t bound u v ↦ loss j hj A card t (by omega) u v)
    rwa [show j+k+(B+(N-(j+k+B))) = N by omega] at est
  have expected : stationaryTraceMean K N L ≤ m*E := by
    unfold L
    rw [stationaryTraceMean_sum]
    simpa only [sum_const,nsmul_eq_mul, m] using (sum_le_sum (fun j hj ↦ lossAt j hj))
  let badL (zs : List V) := ε*m/4 ≤ L zs
  have mark : stationaryTraceMean K N (fun zs ↦ eventIndicator (badL zs)) ≤ 4*E/ε := by
    have point (zs : List V) : (ε*m/4) * eventIndicator (badL zs) ≤ L zs := by
      by_cases hh : badL zs
      · rw [eventIndicator,if_pos hh,mul_one]; exact hh
      · simpa [eventIndicator,hh] using nonneg zs
    have hh := stationary_mono nn N point
    rw [stationary_scale] at hh
    have hh' := hh.trans expected
    apply (le_div_iff₀ ep).mpr
    apply (le_of_mul_le_mul_right (a := m/4) ?_ (by positivity))
    convert hh' using 1 <;> ring
  let badW (zs : List V) := (∑ j ∈ I,W j zs) < ε*m/2
  have localFail : stationaryTraceMean K N (fun zs ↦ eventIndicator (badW zs)) ≤
      (8*((w:ℝ)+1/(1-mixingRate D h)))/(ε^2*m) := by
    apply window_shortfall_bound G dp hp cap expands N w I room ine F _ ep lower
    intro zs
    unfold F eventIndicator; split <;> constructor <;> norm_num
  have point (zs : List V) : eventIndicator ((∑ j ∈ I,Z j zs) < ε*m/4) ≤
      eventIndicator (badW zs) + eventIndicator (badL zs) := by
    have eq : L zs = (∑ j ∈ I,W j zs) - ∑ j ∈ I,Z j zs := sum_sub_distrib _ _
    unfold badW badL eventIndicator
    split <;> split <;> split <;> linarith
  have conclude := stationary_mono nn N point
  have add (P Q : List V → ℝ) : stationaryTraceMean K N (fun zs ↦ P zs + Q zs) =
      stationaryTraceMean K N P + stationaryTraceMean K N Q := by
    simp only [stationaryTraceMean,mul_add,sum_add_distrib,add_div]
  rw [add] at conclude
  exact conclude.trans (add_le_add localFail mark)

theorem selected_full_shortfall [Nonempty V] {D B s k : ℕ} {h ε : ℝ}
    (dp : 0 < D) (hp : 0 < h) (cap : ∀ z,G.degree z ≤ D)
    (expands : ∀ T : Finset V,2*T.card ≤ Fintype.card V → h*(T.card:ℝ) ≤ (cutEdges G (T:Set V)).ncard)
    (sel : ∀ u,Option (ArcWitness G u B s)) (ep : 0 < ε)
    (lower : ε ≤ stationaryTraceMean (lazyKernel G D) (k+(B+k))
      (fun zs ↦ eventIndicator (selectedAt sel (fun A ↦ ArcWindowSafe A k) k zs)))
    (N : ℕ) (I : Finset ℕ) (ine : I.Nonempty) (room : ∀ j ∈ I,j+(k+(B+k)) ≤ N) :
    let w := k+(B+k)
    let E := lateError (mixingRate D h) B (N+1) (Fintype.card V) k
    stationaryTraceMean (lazyKernel G D) N (fun zs ↦ eventIndicator
      ((∑ j ∈ I,eventIndicator (selectedAt sel ArcSafe (j+k) zs)) < ε*I.card/4)) ≤
        (8*((w:ℝ) + 1/(1-mixingRate D h)))/(ε^2*I.card) + 4*E/ε := by
  dsimp only
  let K := lazyKernel G D
  let ρ := mixingRate D h
  have rate := mixingRate_pos_lt_one dp hp
  apply selected_full_shortfall_of_bound dp hp cap expands sel ep lower N I ine room
    (error_nonneg rate.1.le rate.2 B (N+1) (Fintype.card V) k)
  intro j hj A card t bound u v
  have within := room j hj
  have mix (l) (x y : V) : (K^l) x y ≤ 1/(Fintype.card V : ℝ)+ρ^l := by
    have hh := lazyKernel_pointwise_mixing G dp hp cap expands l x y
    linarith [(abs_le.mp hh).2]
  have loss := arc_window_mass_le_full_add K (lazyKernel_row G D) (lazyKernel_nonneg G dp cap)
    (lazyKernel_symm G D) ρ rate.1.le rate.2 mix A k (j+k) t (N+1) u v (by omega) (by omega)
  have enlarge : (2*(A.card:ℝ)) * (((N+1 : ℕ):ℝ)/Fintype.card V + ρ^(k+1)/(1-ρ)) ≤
        (2*(B:ℝ)) * (((N+1 : ℕ):ℝ)/Fintype.card V + ρ^(k+1)/(1-ρ)) := by
    have := sub_pos.mpr rate.2
    have := rate.1
    gcongr
  apply loss.trans
  exact add_le_add_left (add_le_add_right enlarge _) _

/-- An actual occurrence whose two outside segments avoid the region and one
another for their full durations. The witness retains both simple routes. -/
def FullArcAtTime (G : SimpleGraph V) (B s i : ℕ) (zs : List V) : Prop :=
  ∃ (u : V) (a : ArcWitness G u B s), (zs.drop i).head? = some u ∧
    ∃ tail, (zs.drop i).tail = a.short.support.tail ++ tail ∧
      ArcSafe a.region (zs.take (i+1)).reverse (a.tip :: tail)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem full_of_selected {B s i : ℕ} {sel : ∀ u,Option (ArcWitness G u B s)} {zs : List V}
    (hit : selectedAt sel ArcSafe i zs) : FullArcAtTime G B s i zs := by
  obtain ⟨u,h,a,_,tail,eq,safe⟩ := hit
  exact ⟨u,a,h,tail,eq,safe⟩

/-- Joint shortfall of actual full successes, for all increments and periods,
in the eligible finite graphs of one subsequence. Window starts j correspond
to actual arc starts j+k. -/
theorem exists_joint_full_arc_bound {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D m₀ : ℕ} {h η : ℝ}
    (hp : 0 < h) (epos : 0 < η) (orders : Tendsto n atTop atTop)
    (eligible : ∀ i, Eligible (H i) D h η m₀) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) (ε : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S,0 < s) ∧ 0 < ε ∧ ∀ k, ∀ᶠ i in atTop,
        ∀ (N : ℕ) (periods : Finset (Finset ℕ)), (∀ I ∈ periods,I.Nonempty) →
        (∀ I ∈ periods,∀ j ∈ I,j+(k+(B+k)) ≤ N) →
        let w := k+(B+k)
        let E := lateError (mixingRate D h) B (N+1) (n (f i)) k
        stationaryTraceMean (lazyKernel (H (f i)) D) N (fun zs ↦ eventIndicator
          (∃ s ∈ S,∃ I ∈ periods,
            (∑ j ∈ I,eventIndicator (FullArcAtTime (H (f i)) B s (j+k) zs)) < ε*I.card/4)) ≤
          S.card * ∑ I ∈ periods,((8*((w:ℝ) + 1/(1-mixingRate D h))) / (ε^2 * I.card) + 4*E/ε) := by
  classical
  obtain ⟨f,S,B,δ,mono,ne,gcd,spos,pos,all⟩ := exists_dense_finite_ports H hp epos orders eligible
  have dp : 0 < D := by
    have := (eligible 0).2.2.2.1 (Classical.arbitrary (Fin (n 0)))
    omega
  let ε := δ*((1/(2*(D:ℝ)))^B/(B+1:ℝ))
  have ep : 0 < ε := by dsimp [ε]; positivity
  refine ⟨f,S,B,ε,mono,ne,gcd,spos,ep,fun k ↦ ?_⟩
  filter_upwards [all k] with i hi
  intro N periods pne room
  dsimp only
  let G := H (f i)
  have cap (z) : G.degree z ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact ((eligible (f i)).2.2.2.1 z).2
  have expands (T : Finset (Fin (n (f i)))) (small : 2*T.card ≤ Fintype.card (Fin (n (f i)))) :
      h*(T.card:ℝ) ≤ (cutEdges G (T:Set _)).ncard := by
    simpa only [Set.ncard_coe_finset] using (eligible (f i)).2.2.2.2.1 (T:Set _)
      (by simpa only [Set.ncard_coe_finset,Fintype.card_fin] using small)
  let bad (s : ℕ) (I : Finset ℕ) (zs : List (Fin (n (f i)))) :=
    (∑ j ∈ I,eventIndicator (FullArcAtTime G B s (j+k) zs)) < ε*I.card/4
  have nn := lazyKernel_nonneg G dp cap
  apply (stationary_union_bound _ nn N S (fun s zs ↦ ∃ I ∈ periods,bad s I zs)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  apply (stationary_union_bound _ nn N periods (bad s)).trans
  apply sum_le_sum
  intro I hI
  let sel := selectedArc G D B s k
  have lower := selected_local_mass (G := G) dp (by simpa using hi s hs)
  have est := selected_full_shortfall dp hp cap expands sel ep lower N I (pne I hI) (room I hI)
  apply le_trans _ (by simpa only [Fintype.card_fin] using est)
  apply stationary_mono nn
  intro zs
  have counts : ∑ j ∈ I,eventIndicator (selectedAt sel ArcSafe (j+k) zs) ≤
      ∑ j ∈ I,eventIndicator (FullArcAtTime G B s (j+k) zs) := by
    apply sum_le_sum
    intro j _
    by_cases hit : selectedAt sel ArcSafe (j+k) zs
    · simp [eventIndicator,hit,full_of_selected hit]
    · simp [eventIndicator,hit]; split <;> norm_num
  by_cases hh : bad s I zs
  · have low := counts.trans_lt hh
    change eventIndicator (bad s I zs) ≤ eventIndicator _
    rw [show eventIndicator (bad s I zs) = 1 from if_pos hh,show eventIndicator _ = 1 from if_pos low]
  · simp only [eventIndicator,if_neg hh]; split <;> norm_num

theorem joint_full_arc_bound_of_dense_ports {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (H : ∀ i, SimpleGraph (Fin (n i))) {D : ℕ} (dp : 0 < D)
    (cap : ∀ i u, (H i).degree u ≤ D) {h : ℕ → ℝ} (hp : ∀ i, 0 < h i)
    (expands : ∀ i (T : Finset (Fin (n i))), 2*T.card ≤ n i →
      h i*(T.card:ℝ) ≤ (cutEdges (H i) (T:Set _)).ncard)
    {envelope : ℕ → ℝ} (nonnegative : ∀ t, 0 ≤ envelope t)
    (summable : Summable (fun t : ℕ ↦ ((t:ℝ)+1)*envelope t))
    {error : ℕ → ℝ} (errorNonneg : ∀ i, 0 ≤ error i)
    (heat : ∀ i t u v, (lazyKernel (H i) D ^ t) u v ≤ error i + envelope t)
    (f : ℕ → ℕ) (S : Finset ℕ) (B : ℕ) {δ : ℝ} (pos : 0 < δ)
    (dense : ∀ k, ∀ᶠ i in atTop,
      ∀ s ∈ S, δ*n (f i) ≤ ((univ.filter (fun u ↦ FinitePortAt (H (f i)) u D B s k)).card : ℝ)) :
    ∃ ε > 0, ∀ k, ∀ᶠ i in atTop,
      ∀ (N : ℕ) (periods : Finset (Finset ℕ)), (∀ I ∈ periods,I.Nonempty) →
      (∀ I ∈ periods,∀ j ∈ I,j+(k+(B+k)) ≤ N) →
      let w := k+(B+k)
      let E := arcEnvelopeError envelope (error (f i)) B N k
      stationaryTraceMean (lazyKernel (H (f i)) D) N (fun zs ↦ eventIndicator
        (∃ s ∈ S,∃ I ∈ periods,
          (∑ j ∈ I,eventIndicator (FullArcAtTime (H (f i)) B s (j+k) zs)) < ε*I.card/4)) ≤
        S.card * ∑ I ∈ periods,((8*((w:ℝ) + 1/(1-mixingRate D (h (f i))))) / (ε^2 * I.card) + 4*E/ε) := by
  classical
  let ε := δ*((1/(2*(D:ℝ)))^B/(B+1:ℝ))
  have ep : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,ep,fun k ↦ ?_⟩
  filter_upwards [dense k] with i hi
  intro N periods pne room
  dsimp only
  let G := H (f i)
  have degree := cap (f i)
  have expansion (T : Finset (Fin (n (f i)))) (small : 2*T.card ≤ Fintype.card (Fin (n (f i)))) :
      h (f i)*(T.card:ℝ) ≤ (cutEdges G (T:Set _)).ncard :=
    expands (f i) T (by simpa only [Fintype.card_fin] using small)
  let bad (s : ℕ) (I : Finset ℕ) (zs : List (Fin (n (f i)))) :=
    (∑ j ∈ I,eventIndicator (FullArcAtTime G B s (j+k) zs)) < ε*I.card/4
  have nn := lazyKernel_nonneg G dp degree
  apply (stationary_union_bound _ nn N S (fun s zs ↦ ∃ I ∈ periods,bad s I zs)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  apply (stationary_union_bound _ nn N periods (bad s)).trans
  apply sum_le_sum
  intro I hI
  let sel := selectedArc G D B s k
  have lower := selected_local_mass (G := G) dp (by simpa using hi s hs)
  have est := selected_full_shortfall_of_bound dp (hp (f i)) degree expansion sel ep lower
    N I (pne I hI) (room I hI) (arcEnvelopeError_nonneg nonnegative (errorNonneg (f i)) B N k)
  have cost (j : ℕ) (hj : j ∈ I) (A : Finset (Fin (n (f i)))) (card : A.card ≤ B)
      (t : ℕ) (ht : t ≤ N-(j+k)) (u v : Fin (n (f i))) := by
    have within := room I hI j hj
    exact (arc_window_mass_le_full_add_of_envelope (lazyKernel G D) (lazyKernel_row G D) nn
      (lazyKernel_symm G D) (errorNonneg (f i)) nonnegative summable (heat (f i))
      A k (j+k) t N u v (by omega) (by omega)).trans
      (add_le_add_left (arcEnvelopeError_mono_region nonnegative (errorNonneg (f i)) card N k) _)
  apply le_trans _ (est cost)
  apply stationary_mono nn
  intro zs
  have counts : ∑ j ∈ I,eventIndicator (selectedAt sel ArcSafe (j+k) zs) ≤
      ∑ j ∈ I,eventIndicator (FullArcAtTime G B s (j+k) zs) := by
    apply sum_le_sum
    intro j _
    by_cases hit : selectedAt sel ArcSafe (j+k) zs
    · simp [eventIndicator,hit,full_of_selected hit]
    · simp [eventIndicator,hit]; split <;> norm_num
  by_cases hh : bad s I zs
  · have low := counts.trans_lt hh
    change eventIndicator (bad s I zs) ≤ eventIndicator _
    rw [show eventIndicator (bad s I zs) = 1 from if_pos hh,show eventIndicator _ = 1 from if_pos low]
  · simp only [eventIndicator,if_neg hh]; split <;> norm_num

/-- First fix the truncation radius, then pass far enough along the graph
sequence. This order permits the local port estimate at that fixed radius. -/
theorem eventually_lateError_lt {ρ τ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (B : ℕ) (ht : 0 < τ) {L n : ℕ → ℕ}
    (small : Tendsto (fun i ↦ (L i : ℝ)^2 / n i) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, lateError ρ B (L i) (n i) k < τ := by
  have tail := (((tendsto_pow_atTop_nhds_zero_of_lt_one hn hlt).mul_const ρ).div_const
    (1-ρ)).const_mul (2*(B:ℝ)+2/(1-ρ))
  simp only [zero_mul, zero_div, mul_zero] at tail
  have size := small.const_mul (2*(B:ℝ)+1)
  simp only [mul_zero] at size
  filter_upwards [(tendsto_order.mp tail).2 (τ/2) (by positivity)] with k hk
  filter_upwards [(tendsto_order.mp size).2 (τ/2) (by positivity)] with i hi
  have sq : (L i : ℝ) ≤ (L i : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (L i)
  have cmp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sq (by positivity : 0 ≤ (n i : ℝ)))
    (by positivity : 0 ≤ 2*(B:ℝ))
  unfold lateError
  rw [pow_succ]
  simp only [div_eq_mul_inv] at hk hi cmp ⊢
  linarith only [cmp, hk, hi]

end Erdos64.ExpanderExactCycles
