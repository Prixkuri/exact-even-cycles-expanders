import Erdos64.ExpanderDegreeLateEvents
import Erdos64.ExpanderFullOccurrences

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- A full occurrence retains the local degree bound and the radius bound on
the same region that carries both simple routes. -/
def HalfFullArcAtTime (B D s i : ℕ) (zs : List V) : Prop :=
  ∃ (u : V) (a : ArcWitness G u B s), GoodBall G u (2*B) D ∧
    (∀ z ∈ a.region, G.edist u z ≤ ((2*B : ℕ) : ENat)) ∧
    (zs.drop i).head? = some u ∧ ∃ tail, (zs.drop i).tail = a.short.support.tail ++ tail ∧
      ArcSafe a.region (zs.take (i+1)).reverse (a.tip :: tail)

def GoodBallVisit (r D i j : ℕ) (zs : List V) : Prop :=
  ∃ x y, zs[i]? = some x ∧ zs[j]? = some y ∧ GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)

/-- Each late failure can be read at deterministic times on the original
trajectory. The lag of a collision includes the short route length. -/
def HalfLateArcFailure (B D k i : ℕ) (zs : List V) : Prop :=
  (∃ t, t+k < i ∧ GoodBallVisit G (2*B) D i t zs) ∨
  (∃ t, i+k < t ∧ GoodBallVisit G (2*B) D i t zs) ∨
  ∃ ℓ ≤ B, ∃ b ≤ i, ∃ c, (k < b ∨ k < c) ∧
    ∃ z, zs[i-b]? = some z ∧ zs[i+ℓ+c]? = some z

omit [Fintype V] in
private theorem support_append_drop {u v : V} (p : G.Walk u v) (tail : List V) :
    (p.support ++ tail).drop p.length = v :: tail := by
  induction p with
  | nil => simp
  | cons e p ih => simpa [Walk.support_cons,Walk.length_cons] using ih

omit [Fintype V] in
private theorem eq_cons_tail_of_head (l : List V) {u : V} (head : l.head? = some u) :
    l = u :: l.tail := by
  cases l <;> simp_all

theorem halfArcAtTime_of_traceWindow {B D s k j : ℕ} {zs : List V}
    (hit : HalfArcAtTime G B D s k k (traceWindow j (k+(B+k)) zs)) :
    HalfArcAtTime G B D s k (j+k) zs := by
  let slice := traceWindow j (k+(B+k)) zs
  change HalfArcAtTime G B D s k k slice at hit
  obtain ⟨u,hu,cap,A,v,p,q,hp,hq,sp,sq,len,size,card,rad,tail,route,safe⟩ := hit
  have windowAfter : slice.drop k = (zs.drop (j+k)).take (B+k+1) := by
    dsimp [slice,traceWindow]
    rw [List.drop_take,List.drop_drop]
    congr 1
    omega
  have atStart : (zs.drop (j+k)).head? = some u := by
    simpa only [windowAfter,List.head?_take,if_neg (by omega : B+k+1 ≠ 0)] using hu
  have enough : j+k+1 ≤ zs.length := by
    have h : zs[j+k]? = some u := by simpa [List.head?_eq_getElem?,List.getElem?_drop] using atStart
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    omega
  have past : (slice.take (k+1)).reverse = ((zs.take (j+k+1)).reverse).take (k+1) := by
    rw [List.take_reverse,List.length_take,Nat.min_eq_left enough,List.drop_take]
    dsimp [slice,traceWindow]
    rw [List.take_take]
    simp [show j+k+1-(k+1) = j by omega,show j+k+1-j = k+1 by omega]
  have short : slice.drop k = p.support ++ tail := by
    rw [p.support_eq_cons,List.cons_append,← route]
    exact eq_cons_tail_of_head _ hu
  let extra := (zs.drop (j+k)).drop (B+k+1)
  have fullAfter : zs.drop (j+k) = p.support ++ (tail ++ extra) := by
    rw [← List.append_assoc,← short,windowAfter,List.take_append_drop]
  have recent {b z} (le : b ≤ k) (h : ((zs.take (j+k+1)).reverse)[b]? = some z) :
      ((slice.take (k+1)).reverse)[b]? = some z := by
    rwa [past,List.getElem?_take_of_lt (by omega : b < k+1)]
  have next {c z} (le : c ≤ k) (h : (v :: (tail ++ extra))[c]? = some z) :
      (v :: tail)[c]? = some z := by
    by_cases e : extra = []
    · simpa [e] using h
    have larger : B+k+1 ≤ (zs.drop (j+k)).length := by
      have nonzero := List.length_pos_iff.mpr e
      change 0 < ((zs.drop (j+k)).drop (B+k+1)).length at nonzero
      rw [List.length_drop] at nonzero
      omega
    have sz := congrArg List.length (windowAfter.symm.trans short)
    rw [List.length_take,Nat.min_eq_left larger,List.length_append,Walk.length_support] at sz
    have bound : c < (v :: tail).length := by simp only [List.length_cons]; omega
    rw [show v :: (tail ++ extra) = (v :: tail) ++ extra from rfl,
      List.getElem?_append_left bound] at h
    exact h
  refine ⟨u,atStart,cap,A,v,p,q,hp,hq,sp,sq,len,size,card,rad,tail ++ extra,?_,?_,?_,?_⟩
  · rw [fullAfter,p.support_eq_cons]
    rfl
  · exact fun b z pos le hx ↦ safe.1 b z pos le (recent le hx)
  · exact fun c z pos le hy ↦ safe.2.1 c z pos le (next le hy)
  · exact fun b c z lb lc hx hy ↦ safe.2.2 b c z lb lc (recent lb hx) (next lc hy)

theorem halfFullArc_of_no_late_failure {B D s k i : ℕ} {zs : List V}
    (hit : HalfArcAtTime G B D s k i zs) (clear : ¬ HalfLateArcFailure G B D k i zs) :
    HalfFullArcAtTime G B D s i zs := by
  obtain ⟨u,hu,cap,A,v,p,q,hp,hq,sp,sq,len,size,card,rad,tail,route,safe⟩ := hit
  have atStart : zs[i]? = some u := by
    simpa [List.head?_eq_getElem?,List.getElem?_drop] using hu
  have entire : zs.drop i = p.support ++ tail := by
    rw [p.support_eq_cons,List.cons_append,← route]
    exact eq_cons_tail_of_head _ hu
  have after : zs.drop (i+p.length) = v :: tail := by
    rw [← List.drop_drop,entire,support_append_drop]
  have enough : i+1 ≤ zs.length := by
    have h := (List.getElem?_eq_some_iff.mp atStart).choose
    omega
  have past {b z} (hb : ((zs.take (i+1)).reverse)[b]? = some z) :
      b ≤ i ∧ zs[i-b]? = some z := by
    have lt := (List.getElem?_eq_some_iff.mp hb).choose
    rw [List.length_reverse,List.length_take,Nat.min_eq_left enough] at lt
    have eq : b + (i-b) + 1 = (zs.take (i+1)).length := by
      rw [List.length_take,Nat.min_eq_left enough]
      omega
    rw [List.getElem?_reverse' eq,List.getElem?_take_of_lt (by omega : i-b < i+1)] at hb
    exact ⟨by omega,hb⟩
  have future {c z} (hz : (v :: tail)[c]? = some z) : zs[i+p.length+c]? = some z := by
    rw [← after,List.getElem?_drop] at hz
    exact hz
  let a : ArcWitness G u B s := ⟨A,v,p,q,hp,hq,sp,sq,len,size,card⟩
  refine ⟨u,a,cap,rad,hu,tail,route,?_,?_,?_⟩
  · intro b z bpos hx mem
    by_cases small : b ≤ k
    · exact safe.1 b z bpos small hx mem
    · obtain ⟨le,atPast⟩ := past hx
      exact clear (Or.inl ⟨i-b,by omega,u,z,atStart,atPast,cap,rad z mem⟩)
  · intro c z cpos hy mem
    by_cases small : c ≤ k
    · exact safe.2.1 c z cpos small hy mem
    · exact clear (Or.inr (Or.inl ⟨i+p.length+c,by omega,u,z,atStart,future hy,cap,rad z mem⟩))
  · intro b c z hx hy
    by_cases small : b ≤ k ∧ c ≤ k
    · exact safe.2.2 b c z small.1 small.2 hx hy
    · obtain ⟨le,atPast⟩ := past hx
      exact clear (Or.inr (Or.inr ⟨p.length,by omega,b,le,c,by omega,z,atPast,future hy⟩))

open private geometric_tail_le from Erdos64.ExpanderExactCycles
open private late_power_sum_le from Erdos64.ExpanderEscapeArcs
open private walkMean_mono from Erdos64.ExpanderWalkWindows
open private weightedTraceMean_add from Erdos64.ExpanderDegreeCovariance

private theorem goodBallVisit_indicator [DecidableRel G.Adj] (r D i j : ℕ) (zs : List V) :
    eventIndicator (GoodBallVisit G r D i j zs) =
      (zs[i]?).elim 0 (fun x ↦ (zs[j]?).elim 0
        (fun y ↦ eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)))) := by
  have eq (x : V) : (@GoodBall _ _ G (fun a b ↦ Classical.propDecidable (G.Adj a b)) x r D) =
      GoodBall G x r D := congrArg (fun decision ↦ @GoodBall _ _ G decision x r D)
        (Subsingleton.elim _ _)
  cases hi : zs[i]? <;> cases hj : zs[j]? <;> simp [GoodBallVisit,hi,hj,eventIndicator,eq]

private noncomputable def lateBallCount (r D k i N : ℕ) (backwards : Bool) (zs : List V) : ℝ :=
  ∑ a ∈ range (N+1), if k < a ∧ (if backwards then a ≤ i else i+a ≤ N) then
    eventIndicator (GoodBallVisit G r D i (if backwards then i-a else i+a) zs) else 0

omit [Fintype V] in
private theorem indicator_nn (p : Prop) : 0 ≤ eventIndicator p := by
  unfold eventIndicator
  split <;> norm_num

variable [DecidableEq V] [DecidableRel G.Adj] [Nonempty V]
  {h : ℝ} (hp : 0 < h) (mind : ∀ x, 3 ≤ G.degree x)
  (expand : ∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
    h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard)

include hp mind expand in
private theorem lateBallCount_bound (r D k i N : ℕ) (inside : i ≤ N) (backwards : Bool) :
    weightedTraceMean (degreeMass G) (halfLazy G) N (lateBallCount G r D k i N backwards) ≤
    rootedBallBound D r * ((N+1) * ((D : ℝ) / (3 * Fintype.card V)) +
      Real.sqrt D * (Real.sqrt (degreeRate h))^(k+1)/(1-Real.sqrt (degreeRate h))) := by
  let π := degreeMass G
  let K := halfLazy G
  let ρ := Real.sqrt (degreeRate h)
  let c := (D : ℝ) / (3 * Fintype.card V)
  have pos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have mass := degreeMass_sum G (sum_pos (fun u _ ↦ by exact_mod_cast pos u) univ_nonempty)
  have row := fun u ↦ halfLazy_row G u (pos u)
  have nn : 0 ≤ c := by dsimp [c]; positivity
  have small : ρ < 1 := by
    have rate := degreeRate_bounds hp
    dsimp [ρ]
    nlinarith [Real.sq_sqrt rate.1.le,Real.sqrt_nonneg (degreeRate h)]
  unfold lateBallCount
  rw [weightedTraceMean_sum]
  calc
    _ ≤ ∑ a ∈ range (N+1), rootedBallBound D r *
        (c + Real.sqrt D * (if k < a then ρ^a else 0)) := by
      apply sum_le_sum
      intro a ha
      by_cases ok : k < a ∧ (if backwards then a ≤ i else i+a ≤ N)
      · simp only [if_pos ok,if_pos ok.1,goodBallVisit_indicator]
        cases backwards
        · have hi : i+a ≤ N := ok.2
          simpa only [Bool.false_eq_true,if_false,Nat.add_sub_cancel_left] using
            weighted_good_ball_return G hp mind expand (show i ≤ i+a by omega) hi r D
        · have ai : a ≤ i := ok.2
          have eq (zs : List V) :
              ((zs[i]?).elim 0 fun x ↦ (zs[i-a]?).elim 0
                (fun y ↦ eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)))) =
              ((zs[i-a]?).elim 0 fun y ↦ (zs[i]?).elim 0
                (fun x ↦ eventIndicator (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)))) := by
            cases zs[i]? <;> cases zs[i-a]? <;> rfl
          simpa only [if_true,eq,show i-(i-a) = a by omega] using
            weighted_good_ball_return_backwards G hp mind expand (Nat.sub_le i a) inside r D
      · simp only [if_neg ok,weightedTraceMean_const mass row]
        apply mul_nonneg (Nat.cast_nonneg _)
        exact add_nonneg nn (mul_nonneg (Real.sqrt_nonneg _) (by split <;> positivity))
    _ = rootedBallBound D r *
        ((N+1) * c + Real.sqrt D * ∑ a ∈ range (N+1), if k < a then ρ^a else 0) := by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (geometric_tail_le ρ (Real.sqrt_nonneg _) small (N+1) (k+1))
          (Real.sqrt_nonneg _)) _) (Nat.cast_nonneg _)

private noncomputable def lateRepeatCount (B k i N : ℕ) (zs : List V) : ℝ :=
  ∑ ℓ ∈ range (B+1), ∑ b ∈ range (N+1), ∑ c ∈ range (N+1),
    if b ≤ i ∧ i+ℓ+c ≤ N ∧ (k < b ∨ k < c) then
      eventIndicator (∃ z, zs[i-b]? = some z ∧ zs[i+ℓ+c]? = some z) else 0

omit [Fintype V] in
private theorem repeat_indicator (i j : ℕ) (zs : List V) :
    eventIndicator (∃ z, zs[i]? = some z ∧ zs[j]? = some z) =
      (zs[i]?).elim 0 (fun x ↦ (zs[j]?).elim 0
        (fun y ↦ eventIndicator (x = y))) := by
  cases zs[i]? <;> cases zs[j]? <;> simp [eventIndicator,eq_comm]

include hp mind expand in
private theorem lateRepeatCount_bound (B k i N : ℕ) :
    weightedTraceMean (degreeMass G) (halfLazy G) N (lateRepeatCount B k i N) ≤
    (B+1)*((N+1)^2*(∑ z, (degreeMass G z)^2) +
      2*(Real.sqrt (degreeRate h)^(k+1)/(1-Real.sqrt (degreeRate h))) *
        (1/(1-Real.sqrt (degreeRate h)))) := by
  let π := degreeMass G
  let K := halfLazy G
  let ρ := Real.sqrt (degreeRate h)
  let χ := ∑ z, (degreeMass G z)^2
  have pos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have mass := degreeMass_sum G (sum_pos (fun u _ ↦ by exact_mod_cast pos u) univ_nonempty)
  have row := fun u ↦ halfLazy_row G u (pos u)
  have nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have small : ρ < 1 := by
    have rate := degreeRate_bounds hp
    dsimp [ρ]
    nlinarith [Real.sq_sqrt rate.1.le,Real.sqrt_nonneg (degreeRate h)]
  unfold lateRepeatCount
  simp_rw [weightedTraceMean_sum]
  calc
    _ ≤ ∑ ℓ ∈ range (B+1), ∑ b ∈ range (N+1), ∑ c ∈ range (N+1),
        (χ + if k < b ∨ k < c then ρ ^ (b+c) else 0) := by
      apply sum_le_sum
      intro ℓ _
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      by_cases ok : b ≤ i ∧ i+ℓ+c ≤ N ∧ (k < b ∨ k < c)
      · simp only [if_pos ok,if_pos ok.2.2,repeat_indicator]
        have result := weighted_heat_repeated_vertex G hp mind expand
          (i := i-b) (j := i+ℓ+c) (N := N) (by omega) ok.2.1
        rw [show i+ℓ+c-(i-b) = ℓ+(b+c) by omega] at result
        refine result.trans (add_le_add_left ?_ _)
        rw [pow_add]
        exact mul_le_of_le_one_left (pow_nonneg nn _) (pow_le_one₀ nn small.le)
      · simp only [if_neg ok,weightedTraceMean_const mass row]
        exact add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (by split <;> positivity)
    _ = (B+1)*((N+1)^2*χ + ∑ b ∈ range (N+1), ∑ c ∈ range (N+1),
        if k < b ∨ k < c then ρ ^ (b+c) else 0) := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (late_power_sum_le nn small N N k) _)
        (by positivity)

omit [DecidableEq V] [DecidableRel G.Adj] [Nonempty V] in
private theorem lateBallCount_nn (r D k i N : ℕ) (backwards : Bool) (zs : List V) :
    0 ≤ lateBallCount G r D k i N backwards zs := by
  apply sum_nonneg
  intro a _
  exact ite_nonneg (indicator_nn _) le_rfl

omit [DecidableEq V] [Fintype V] [Nonempty V] in
private theorem lateRepeatCount_nn (B k i N : ℕ) (zs : List V) :
    0 ≤ lateRepeatCount B k i N zs := by
  apply sum_nonneg
  intro ℓ _
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro c _
  split
  · exact indicator_nn _
  · rfl

omit [DecidableEq V] [DecidableRel G.Adj] [Nonempty V] in
private theorem one_le_lateBallCount {r D k i N a : ℕ} (backwards : Bool) {zs : List V}
    (inRange : a ≤ N) (test : k < a ∧ (if backwards then a ≤ i else i+a ≤ N))
    (visit : GoodBallVisit G r D i (if backwards then i-a else i+a) zs) :
    1 ≤ lateBallCount G r D k i N backwards zs := by
  unfold lateBallCount
  apply le_trans _ (single_le_sum
    (f := fun b ↦ if k < b ∧ (if backwards then b ≤ i else i+b ≤ N) then
      eventIndicator (GoodBallVisit G r D i (if backwards then i-b else i+b) zs) else 0)
    (fun _ _ ↦ ite_nonneg (indicator_nn _) le_rfl) (mem_range.mpr (by omega : a < N+1)))
  simp [test,visit,eventIndicator]

omit [DecidableEq V] [Fintype V] [Nonempty V] in
private theorem one_le_lateRepeatCount {B k i N ℓ b c : ℕ} {zs : List V}
    (ell : ℓ ≤ B) (bl : b ≤ N) (cl : c ≤ N)
    (valid : b ≤ i ∧ i+ℓ+c ≤ N ∧ (k < b ∨ k < c))
    (hit : ∃ z, zs[i-b]? = some z ∧ zs[i+ℓ+c]? = some z) :
    1 ≤ lateRepeatCount B k i N zs := by
  let f (e x y : ℕ) := if x ≤ i ∧ i+e+y ≤ N ∧ (k < x ∨ k < y) then
    eventIndicator (∃ z, zs[i-x]? = some z ∧ zs[i+e+y]? = some z) else 0
  have nn (e x y) : 0 ≤ f e x y := by
    dsimp [f]
    split
    · exact indicator_nn _
    · rfl
  have value : f ℓ b c = 1 := by simp [f,valid,hit,eventIndicator]
  rw [← value]
  calc
    _ ≤ ∑ y ∈ range (N+1), f ℓ b y := single_le_sum (f := f ℓ b)
      (fun y _ ↦ nn ℓ b y) (mem_range.mpr (by omega : c < N+1))
    _ ≤ ∑ x ∈ range (N+1), ∑ y ∈ range (N+1), f ℓ x y :=
      single_le_sum (f := fun x ↦ ∑ y ∈ range (N+1), f ℓ x y)
        (fun x _ ↦ sum_nonneg (fun y _ ↦ nn ℓ x y)) (mem_range.mpr (by omega : b < N+1))
    _ ≤ _ := single_le_sum (f := fun e ↦ ∑ x ∈ range (N+1), ∑ y ∈ range (N+1), f e x y)
      (fun e _ ↦ sum_nonneg (fun x _ ↦ sum_nonneg (fun y _ ↦ nn e x y)))
      (mem_range.mpr (by omega : ℓ < B+1))

omit [DecidableEq V] [DecidableRel G.Adj] [Nonempty V] in
private theorem lateFailure_score_le {B D k i N : ℕ} {zs : List V}
    (inside : i ≤ N) (length : zs.length = N+1) (bad : HalfLateArcFailure G B D k i zs) :
    1 ≤ (lateBallCount G (2*B) D k i N true zs + lateBallCount G (2*B) D k i N false zs) +
      lateRepeatCount B k i N zs := by
  have left := lateBallCount_nn G (2*B) D k i N true zs
  have right := lateBallCount_nn G (2*B) D k i N false zs
  have repeatNN := lateRepeatCount_nn (V := V) B k i N zs
  have within {j z} (hit : zs[j]? = some z) : j ≤ N := by
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    omega
  rcases bad with ⟨t,early,hit⟩ | ⟨t,late,hit⟩ | ⟨ℓ,el,b,bl,c,lc,z,hx,hy⟩
  · have one := one_le_lateBallCount G (r := 2*B) (D := D) (i := i) (k := k) (N := N) (a := i-t)
      true (by omega) (by simp; omega) (by simpa only [if_true,show i-(i-t) = t by omega] using hit)
    linarith
  · obtain ⟨x,y,hx,hy,cap,near⟩ := hit
    have tN := within hy
    have one := one_le_lateBallCount G (r := 2*B) (D := D) (i := i) (k := k) (N := N) (a := t-i)
      false (by omega) (by simp; omega) (by
        simpa only [Bool.false_eq_true,if_false,show i+(t-i) = t by omega]
          using (show GoodBallVisit G (2*B) D i t zs from ⟨x,y,hx,hy,cap,near⟩))
    linarith
  · have tN := within hy
    have one := one_le_lateRepeatCount (B := B) (k := k) (N := N) el (by omega) (by omega)
      ⟨bl,tN,lc⟩ ⟨z,hx,hy⟩
    linarith

/-- The two return estimates and the equality estimate per observation. -/
noncomputable def degreeLateError (ρ : ℝ) (B D L n k : ℕ) (χ : ℝ) : ℝ :=
  2 * rootedBallBound D (2*B) * ((L : ℝ) * ((D : ℝ) / (3 * n)) +
    Real.sqrt D * ρ^(k+1)/(1-ρ)) +
  (B+1)*((L : ℝ)^2*χ + 2*(ρ^(k+1)/(1-ρ))*(1/(1-ρ)))

include hp mind expand in
/-- The expected loss when extending a locally successful occurrence to the
complete trace. The estimates charge only late visits and late equalities. -/
theorem weighted_lost_arc_bound (B D s k j N : ℕ) (inside : j+k ≤ N) :
    let ρ := Real.sqrt (degreeRate h)
    let π := degreeMass G
    let K := halfLazy G
    weightedTraceMean π K N (fun zs ↦ eventIndicator
          (HalfArcAtTime G B D s k k (traceWindow j (k+(B+k)) zs) ∧
            ¬ HalfFullArcAtTime G B D s (j+k) zs)) ≤
      degreeLateError ρ B D (N+1) (Fintype.card V) k (∑ z, (π z)^2) := by
  simp only [degreeLateError,Nat.cast_add,Nat.cast_one]
  let i := j+k
  let π := degreeMass G
  let K := halfLazy G
  have vp : 0 < volume G := sum_pos
    (fun u _ ↦ by exact_mod_cast ((Nat.zero_lt_succ 2).trans_le (mind u))) univ_nonempty
  let lost (zs : List V) := HalfArcAtTime G B D s k k (traceWindow j (k+(B+k)) zs) ∧
      ¬ HalfFullArcAtTime G B D s i zs
  have score (zs : List V) (len : zs.length = N+1) :
      eventIndicator (lost zs) ≤
        ((lateBallCount G (2*B) D k i N true zs + lateBallCount G (2*B) D k i N false zs) +
          lateRepeatCount B k i N zs) := by
    have left := lateBallCount_nn G (2*B) D k i N true zs
    have right := lateBallCount_nn G (2*B) D k i N false zs
    have rep := lateRepeatCount_nn (V := V) B k i N zs
    by_cases hit : lost zs
    · have bad : HalfLateArcFailure G B D k i zs := by
        by_contra clear
        exact hit.2 (halfFullArc_of_no_late_failure G (halfArcAtTime_of_traceWindow G hit.1) clear)
      rw [show eventIndicator (lost zs) = 1 from if_pos hit]
      exact lateFailure_score_le G inside len bad
    · rw [show eventIndicator (lost zs) = 0 from if_neg hit]
      linarith
  have bd : weightedTraceMean π K N (fun zs ↦ eventIndicator (lost zs)) ≤
      weightedTraceMean π K N (fun zs ↦
        (lateBallCount G (2*B) D k i N true zs + lateBallCount G (2*B) D k i N false zs) +
          lateRepeatCount B k i N zs) :=
    sum_le_sum (fun u _ ↦ mul_le_mul_of_nonneg_left (walkMean_mono K (halfLazy_nonneg G) score)
      (div_nonneg (Nat.cast_nonneg _) vp.le))
  simp only [weightedTraceMean_add] at bd
  have left := lateBallCount_bound G hp mind expand (2*B) D k i N inside true
  have right := lateBallCount_bound G hp mind expand (2*B) D k i N inside false
  have rep := lateRepeatCount_bound G hp mind expand B k i N
  refine bd.trans ((add_le_add (add_le_add left right) rep).trans_eq ?_)
  ring

end Erdos64.ExpanderDegreeMoments
