import Erdos64.ExpanderSampleRoutes

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open private localWalkMean_mono_on_traces localLazyKernel_nonneg localLazyKernel_row
  localWalkMean_const from Erdos64.ExpanderEscapeArcs
open private mean_nonneg from Erdos64.ExpanderEscapePrefixes

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

/-- Restart bound at a deterministic time, retaining the cost of reaching
the specified vertex as an upper bound of one. -/
private theorem restart_le [DecidableEq V] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) (m h : ℕ) (r u : V) (f : List V → ℝ)
    (pos : ∀ xs, 0 ≤ f xs) :
    localWalkMean (lazySuccessors G) (localLazyKernel G D) (h+m) r
      (fun xs ↦ if xs[m]? = some u then f (xs.drop m) else 0) ≤
      localWalkMean (lazySuccessors G) (localLazyKernel G D) h u f := by
  let M := localWalkMean (lazySuccessors G) (localLazyKernel G D)
  have valid a b (_ : b ∈ lazySuccessors G a) : True := trivial
  induction m generalizing r with
  | zero =>
    by_cases eq : r = u
    · subst r
      apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
      intro xs _ hx _
      simpa [List.head?_eq_getElem?] using
        (show (if xs.head? = some u then f xs else 0) ≤ f xs by simp [hx])
    · apply le_trans _ (mean_nonneg G dpos cap h u f pos)
      rw [← localWalkMean_const (localLazyKernel_row G D) h r 0]
      apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) valid
      intro xs _ hx _
      have ne : xs[0]? ≠ some u := by simpa [← List.head?_eq_getElem?, hx] using eq
      simp [ne, localWalkMean_const (localLazyKernel_row G D)]
  | succ m ih =>
    simp only [Nat.add_succ, localWalkMean, List.getElem?_cons_succ, List.drop_succ_cons]
    calc
      _ ≤ ∑ z ∈ lazySuccessors G r, localLazyKernel G D r z * M h u f :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ih z) (localLazyKernel_nonneg G dpos cap r z)
      _ = _ := by rw [← sum_mul, localLazyKernel_row, one_mul]

/-- A fixed pair of sample labels and fixed cut times contributes at most
the escape mass from the two observed tips. The cut times can differ. -/
theorem fixed_tail_event_le_escapeMass [DecidableEq V] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) (A : Finset V) (r s u v : V) (N i j h : ℕ)
    (left : i+h ≤ N) (right : j+h ≤ N) :
    localTwoWalkMean G D N N r s (fun xs ys ↦ eventIndicator
      (xs[i]? = some u ∧ ys[j]? = some v ∧ ArcSafe A (xs.drop i) (ys.drop j))) ≤
      escapeMass G D A u v h := by
  classical
  let M := localWalkMean (lazySuccessors G) (localLazyKernel G D)
  let w (xs ys : List V) := eventIndicator (ArcWindowSafe A h xs ys)
  have nn (xs ys : List V) : 0 ≤ w xs ys := by dsimp [w,eventIndicator]; split <;> norm_num
  have ij : N-i+i = N := by omega
  have jj : N-j+j = N := by omega
  have window (xs ys : List V) (safe : ArcSafe A xs ys) : ArcWindowSafe A h xs ys :=
    ⟨fun t z pos _ ↦ safe.1 t z pos, fun t z pos _ ↦ safe.2.1 t z pos,
      fun b c z _ _ ↦ safe.2.2 b c z⟩
  have first : localTwoWalkMean G D N N r s (fun xs ys ↦ eventIndicator
      (xs[i]? = some u ∧ ys[j]? = some v ∧ ArcSafe A (xs.drop i) (ys.drop j))) ≤
      M N r (fun xs ↦ if xs[i]? = some u then M (N-j) v (w (xs.drop i)) else 0) := by
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) (fun _ _ _ ↦ True.intro)
    intro xs _ _ _
    dsimp only
    by_cases hx : xs[i]? = some u
    · rw [if_pos hx]
      have bound := restart_le G dpos cap j (N-j) s v (w (xs.drop i)) (nn _)
      rw [jj] at bound
      apply le_trans _ bound
      apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap) (fun _ _ _ ↦ True.intro)
      intro ys _ _ _
      by_cases hy : ys[j]? = some v
      · by_cases safe : ArcSafe A (xs.drop i) (ys.drop j)
        · simp [eventIndicator,w,hx,hy,safe,window _ _ safe]
        · simpa [eventIndicator,hx,hy,safe] using nn (xs.drop i) (ys.drop j)
      · simp [eventIndicator, hy]
    · simp [eventIndicator,hx,localWalkMean_const (localLazyKernel_row G D)]
  have second := restart_le G dpos cap i (N-i) r u (fun xs ↦ M (N-j) v (w xs))
    (fun xs ↦ mean_nonneg G dpos cap _ _ _ (nn xs))
  rw [ij] at second
  exact (first.trans second).trans_eq (localArcWindowMean_eq_escapeMass G dpos cap A u v
    (by omega : h ≤ N-i) (by omega : h ≤ N-j))

open private localWalkMean_sum localWalkMean_add from Erdos64.ExpanderEscapeArcs
open private localWalkMean_mul_right from Erdos64.ExpanderShorePaths
open private sampleMean_mono sampleMean_add sampleMean_zero sampleMean_pairCost pairCost pairCost_le
  indicator_exists_mem_le_sum from Erdos64.ExpanderEscapeSamples

private theorem independent_swap (D n m : ℕ) (u v : V) (f : List V → List V → ℝ) :
    localTwoWalkMean G D n m u v f = localTwoWalkMean G D m n v u (fun ys xs ↦ f xs ys) := by
  let M := localWalkMean (lazySuccessors G) (localLazyKernel G D)
  change M n u (fun xs ↦ M m v (f xs)) = M m v (fun ys ↦ M n u (fun xs ↦ f xs ys))
  induction n generalizing u f with
  | zero => rfl
  | succ n ih =>
    simp only [M, localWalkMean, localWalkMean_sum]
    apply sum_congr rfl
    intro z _
    have h := ih z (fun xs ys ↦ f (u :: xs) ys)
    simp only [M] at h
    rw [h]
    simp_rw [mul_comm (localLazyKernel G D u z), localWalkMean_mul_right]

private theorem pairIndicator_le_cost {α : Type*} (ss : List α) (E : α → α → Prop) :
    eventIndicator (∃ a ∈ ss, ∃ b ∈ ss, a ≠ b ∧ E a b) ≤
      pairCost (fun a b ↦ eventIndicator (E a b) + eventIndicator (E b a)) ss := by
  classical
  induction ss with
  | nil => simp [eventIndicator, pairCost]
  | cons c cs ih =>
    let prev := ∃ a ∈ cs, ∃ b ∈ cs, a ≠ b ∧ E a b
    let meets := ∃ a ∈ cs, E c a ∨ E a c
    have row := indicator_exists_mem_le_sum cs (fun a ↦ E c a ∨ E a c)
    have rowLe (as : List α) : (as.map (fun a ↦ eventIndicator (E c a ∨ E a c))).sum ≤
        (as.map (fun a ↦ eventIndicator (E c a) + eventIndicator (E a c))).sum := by
      induction as with
      | nil => simp
      | cons a as ind =>
        apply add_le_add _ ind
        by_cases ab : E c a <;> by_cases ba : E a c <;> simp [eventIndicator, ab, ba]
    apply le_trans _ (add_le_add (row.trans (rowLe cs)) ih)
    change eventIndicator _ ≤ eventIndicator meets + eventIndicator prev
    by_cases m : meets <;> by_cases p : prev <;>
      simp only [eventIndicator, m, p, if_true, if_false]
    all_goals split <;> try norm_num
    rename_i yes
    obtain ⟨a,ha,b,hb,ne,e⟩ := yes
    rcases List.mem_cons.mp ha with ac | inA
    · rcases List.mem_cons.mp hb with bc | inB
      · exact (ne (ac.trans bc.symm)).elim
      · exact (m ⟨_,inB,Or.inl (ac ▸ e)⟩).elim
    · rcases List.mem_cons.mp hb with bc | inB
      · exact (m ⟨_,inA,Or.inr (bc ▸ e)⟩).elim
      · exact (p ⟨_,inA,_,inB,ne,e⟩).elim

/-- For fixed times, tips and forbidden set, searching all ordered pairs
of different samples costs at most twice the square of the number of
samples. This includes pairs selected after seeing the traces. -/
theorem sample_fixed_tail_le [DecidableEq V] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) (rs : List V) (A : Finset V) (u v : V) (N i j h : ℕ)
    (left : i+h ≤ N) (right : j+h ≤ N) :
    sampleMean G D N rs (fun ss ↦ eventIndicator
      (∃ xs ∈ ss, ∃ ys ∈ ss, xs ≠ ys ∧
        (xs[i]? = some u ∧ ys[j]? = some v ∧ ArcSafe A (xs.drop i) (ys.drop j)))) ≤
      (rs.length : ℝ)^2 * (2 * escapeMass G D A u v h) := by
  let E (xs ys : List V) := xs[i]? = some u ∧ ys[j]? = some v ∧ ArcSafe A (xs.drop i) (ys.drop j)
  let b := escapeMass G D A u v h
  have nonneg : 0 ≤ b := mean_nonneg G dpos cap _ _ _ (fun xs ↦ mean_nonneg G dpos cap
    _ _ _ (fun ys ↦ by dsimp [eventIndicator]; split <;> norm_num))
  apply (sampleMean_mono G dpos cap N rs _ _ (fun ss ↦ pairIndicator_le_cost ss E)).trans
  rw [sampleMean_pairCost]
  apply pairCost_le rs _ (by dsimp only [b] at *; positivity)
  intro r s
  have fwd := fixed_tail_event_le_escapeMass G dpos cap A r s u v N i j h left right
  have rev := fixed_tail_event_le_escapeMass G dpos cap A s r u v N i j h left right
  rw [independent_swap] at rev
  rw [two_mul]
  simpa only [localTwoWalkMean, localWalkMean_add, E] using add_le_add fwd rev

private theorem sampleMean_finset_sum {ι : Type*} (D n : ℕ) (rs : List V) (I : Finset ι)
    (f : ι → List (List V) → ℝ) :
    sampleMean G D n rs (fun ss ↦ ∑ i ∈ I, f i ss) = ∑ i ∈ I, sampleMean G D n rs (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [sampleMean_zero]
  | insert i I hi ih => simp only [sum_insert hi, sampleMean_add, ih]

private theorem indicator_finset_union {ι : Type*} (I : Finset ι) (P : ι → Prop) :
    eventIndicator (∃ i ∈ I, P i) ≤ ∑ i ∈ I, eventIndicator (P i) := by
  classical
  have nn (i : ι) : 0 ≤ eventIndicator (P i) := by unfold eventIndicator; split <;> norm_num
  by_cases found : ∃ i ∈ I, P i
  · obtain ⟨i,hi,pi⟩ := found
    exact (show eventIndicator (∃ j ∈ I, P j) = eventIndicator (P i) from
      (if_pos ⟨i,hi,pi⟩).trans (if_pos pi).symm).le.trans
      (Finset.single_le_sum (f := fun j ↦ eventIndicator (P j)) (fun j _ ↦ nn j) hi)
  · exact (show eventIndicator (∃ i ∈ I, P i) = 0 from if_neg found).le.trans
      (Finset.sum_nonneg (fun i _ ↦ nn i))

private abbrev TipChoice (V : Type*) := Finset V × V × V × ℕ × ℕ

private def GoodTips [DecidableEq V] (A : Finset V) (x y : V) (c : TipChoice V) : Prop :=
  A ⊆ c.1 ∧ ∃ (p : G.Walk x c.2.1) (q : G.Walk y c.2.2.1),
    (∀ z ∈ p.support.tail, z ∉ A) ∧ (∀ z ∈ q.support.tail, z ∉ A) ∧
    Disjoint p.support.toFinset q.support.toFinset ∧
    ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ c.1

private def TipEvent (c : TipChoice V) (ss : List (List V)) : Prop :=
  ∃ xs ∈ ss, ∃ ys ∈ ss, xs ≠ ys ∧ xs[c.2.2.2.1]? = some c.2.1 ∧
    ys[c.2.2.2.2]? = some c.2.2.1 ∧
    ArcSafe c.1 (xs.drop c.2.2.2.1) (ys.drop c.2.2.2.2)

open private finite_rootedBall edist_le_of_lazyTrace localTwoWalkMean_mono_lengths
  from Erdos64.ExpanderEscapeArcs
open private sampleMean_mono_valid from Erdos64.ExpanderSampleRoutes
open private related_start from Erdos64.ExpanderSampleRoutes

private theorem cover_candidates_of_tail_control [DecidableEq V] {x y : V} {B : Finset V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D) :
    ∃ (rs : List V) (I : Finset (TipChoice V)) (L : ℕ),
      (∀ c ∈ I, GoodTips G (insert x (insert y B)) x y c ∧ c.2.2.2.1 ≤ L ∧ c.2.2.2.2 ≤ L) ∧
      ∃ ε > 0, ∀ h, ε ≤ sampleMean G D (L+h) rs (fun ss ↦ eventIndicator (∃ c ∈ I, TipEvent c ss)) := by
  classical
  obtain ⟨rs, roots, k, L, kl, ε, pos, good⟩ :=
    shore.routed_samples_avoid_initial_network_of_tail_control noShore dpos cap control
  let A := insert x (insert y B)
  let ball (r : V) := (finite_rootedBall G r (k+1)).toFinset
  let F := A ∪ (ball x ∪ ball y)
  let times := Finset.range (L+1)
  let I := (F.powerset ×ˢ F ×ˢ F ×ˢ times ×ˢ times).filter (GoodTips G A x y)
  refine ⟨rs,I,L,?_,ε,pos,fun h ↦ (good (L+h)).trans ?_⟩
  · intro c hc
    obtain ⟨mem,ok⟩ := Finset.mem_filter.mp hc
    simp only [mem_product, times, mem_range] at mem
    exact ⟨ok, by omega, by omega⟩
  apply sampleMean_mono_valid G dpos cap
  intro ss aligned
  dsimp only
  unfold eventIndicator
  split
  · rename_i success
    obtain ⟨_, routed, safe, early, _⟩ := success
    obtain ⟨xs,hx,ys,hy,ne,m,hm,n,hn',u,v,ux,vy,⟨p,q,hp,hq,dis,out,inside⟩,tail⟩ :=
      (routed (by omega)).exists_safe_tails safe early
    let T := A ∪ (ss.map (List.take (k+2))).flatten.toFinset
    have sub : T ⊆ F := by
      intro z hz
      rcases mem_union.mp hz with root | mem
      · exact mem_union_left _ root
      obtain ⟨pre,hpre,hz⟩ := List.mem_flatten.mp (List.mem_toFinset.mp mem)
      obtain ⟨ws,hws,rfl⟩ := List.mem_map.mp hpre
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp hz
      have small := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).1 (List.length_take_le ..)
      rw [List.getElem?_take_of_lt small] at hit
      obtain ⟨r,hr,head,_,chain⟩ := related_start aligned hws
      have dist : G.edist r z ≤ (k+1 : ℕ) := (edist_le_of_lazyTrace head chain hit).trans
        (by exact_mod_cast Nat.le_of_lt_succ small)
      have near : z ∈ ball r := by simpa [ball,rootedBall] using dist
      exact mem_union_right _ ((roots r hr).elim (fun eq ↦ mem_union_left _ (eq ▸ near))
        (fun eq ↦ mem_union_right _ (eq ▸ near)))
    have noStart {a b} (w : G.Walk a b) (path : w.IsPath) : a ∉ w.support.tail := by
      have nodup := path.support_nodup
      rw [w.support_eq_cons] at nodup
      exact (List.nodup_cons.mp nodup).1
    have ok : GoodTips G A x y (T,u,v,m,n) := by
      refine ⟨Finset.subset_union_left, p,q,?_,?_,dis,inside⟩
      · intro z hz
        have mem := List.mem_of_mem_tail hz
        have nx : z ≠ x := fun e ↦ noStart p hp (e ▸ hz)
        have ny : z ≠ y := fun e ↦ Finset.disjoint_left.mp dis (List.mem_toFinset.mpr mem)
          (List.mem_toFinset.mpr (e ▸ q.start_mem_support))
        simp [A,nx,ny,out z (Or.inl mem)]
      · intro z hz
        have mem := List.mem_of_mem_tail hz
        have ny : z ≠ y := fun e ↦ noStart q hq (e ▸ hz)
        have nx : z ≠ x := fun e ↦ Finset.disjoint_left.mp dis
          (List.mem_toFinset.mpr (e ▸ p.start_mem_support)) (List.mem_toFinset.mpr mem)
        simp [A,nx,ny,out z (Or.inr mem)]
    have member : (T,u,v,m,n) ∈ I := Finset.mem_filter.mpr ⟨by
      simp [Finset.mem_powerset,sub, sub (inside u (Or.inl p.end_mem_support)),
        sub (inside v (Or.inr q.end_mem_support)),times, Nat.lt_succ_of_le hm, Nat.lt_succ_of_le hn'],ok⟩
    rw [if_pos ⟨_,member,xs,hx,ys,hy,ne,ux,vy,tail⟩]
  · split <;> norm_num


private theorem transfer_good_tips [DecidableEq V] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ z, G.degree z ≤ D) {A : Finset V} {x y : V} {c : TipChoice V}
    (good : GoodTips G A x y c) (escape : SimultaneousEscape G D c.1 c.2.1 c.2.2.1) :
    SimultaneousEscape G D A x y := by
  obtain ⟨incl,p,q,left,right,dis,stay⟩ := good
  apply simultaneousEscape_prepend_paths G dpos cap A p q left right dis
  obtain ⟨δ,pos,lower⟩ := escape
  refine ⟨δ,pos,fun n ↦ (lower n).trans ?_⟩
  apply localTwoWalkMean_mono_lengths G dpos cap
  intro xs ys _ _
  have sub : A ∪ p.support.toFinset ∪ q.support.toFinset ⊆ c.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with old | hq
    · rcases Finset.mem_union.mp old with ha | hp
      · exact incl ha
      · exact stay z (Or.inl (List.mem_toFinset.mp hp))
    · exact stay z (Or.inr (List.mem_toFinset.mp hq))
  change eventIndicator (ArcSafe c.1 xs ys) ≤ eventIndicator (ArcSafe _ xs ys)
  unfold eventIndicator
  split
  · rename_i h
    rw [if_pos (show ArcSafe _ xs ys from ⟨fun t z pos hit hz ↦ h.1 t z pos hit (sub hz),
      fun t z pos hit hz ↦ h.2.1 t z pos hit (sub hz), h.2.2⟩)]
  · split <;> norm_num

private theorem exists_escape_of_tip_events [DecidableEq V] {D : ℕ} (dpos : 0 < D)
    (cap : ∀ u, G.degree u ≤ D) (rs : List V) (I : Finset (TipChoice V)) (L : ℕ)
    (timesBound : ∀ c ∈ I, c.2.2.2.1 ≤ L ∧ c.2.2.2.2 ≤ L) {ε : ℝ} (pos : 0 < ε)
    (lower : ∀ h, ε ≤ sampleMean G D (L+h) rs (fun ss ↦ eventIndicator (∃ c ∈ I, TipEvent c ss))) :
    ∃ c ∈ I, SimultaneousEscape G D c.1 c.2.1 c.2.2.1 := by
  classical
  by_contra failure
  let M (c : TipChoice V) (h : ℕ) := escapeMass G D c.1 c.2.1 c.2.2.1 h
  let C := 2 * (rs.length : ℝ)^2
  have cp : 0 ≤ C := by dsimp [C]; positivity
  let η := ε / (((I.card : ℝ) + 1) * (C + 1))
  have ep : 0 < η := by dsimp [η]; positivity
  have tiny (c) (hc : c ∈ I) : ∃ h, M c h < η := by
    by_contra! neg
    exact failure ⟨c,hc,η,ep,neg⟩
  obtain ⟨h, all⟩ : ∃ h, ∀ c ∈ I, M c h < η := by
    have pick (J : Finset (TipChoice V)) (sub : J ⊆ I) : ∃ h, ∀ c ∈ J, M c h < η := by
      induction J using Finset.induction_on with
      | empty => exact ⟨0,by simp⟩
      | insert c J _ ih =>
        obtain ⟨m,hm⟩ := tiny c (sub (by simp))
        obtain ⟨n,hn'⟩ := ih (Finset.Subset.trans (Finset.subset_insert ..) sub)
        refine ⟨max m n,fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (escapeMass_antitone G dpos cap _ _ _ (le_max_left ..)).trans_lt hm
        · exact (escapeMass_antitone G dpos cap _ _ _ (le_max_right ..)).trans_lt (hn' b hb)
    exact pick I (fun _ h ↦ h)
  have union := (lower h).trans (sampleMean_mono G dpos cap (L+h) rs _ _
    (fun ss ↦ indicator_finset_union I (fun c ↦ TipEvent c ss)))
  rw [sampleMean_finset_sum] at union
  have each (c) (hc : c ∈ I) : sampleMean G D (L+h) rs (fun ss ↦ eventIndicator (TipEvent c ss)) ≤ C * η := by
    have times := timesBound c hc
    apply (sample_fixed_tail_le G dpos cap rs c.1 c.2.1 c.2.2.1 (L+h) c.2.2.2.1
      c.2.2.2.2 h (by omega) (by omega)).trans
    calc
      _ = C * M c h := by dsimp [M,C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (all c hc).le cp
  have upper := union.trans (sum_le_sum each)
  simp only [sum_const, nsmul_eq_mul] at upper
  have scale : η * (((I.card : ℝ)+1)*(C+1)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg ep.le cp, mul_nonneg ep.le (Nat.cast_nonneg (α := ℝ) I.card)]

/-- The external simultaneous escape required in the finite two-cut
branch, from the actual roots and the original shore assumptions. -/
theorem IsTwoVertexShore.simultaneousEscape_of_tail_control [DecidableEq V] {x y : V} {B : Finset V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D)
    (control : WalkTailControl G D) :
    SimultaneousEscape G D (insert x (insert y B)) x y := by
  classical
  obtain ⟨rs,I,L,ok,ε,pos,lower⟩ := cover_candidates_of_tail_control G shore noShore dpos cap control
  obtain ⟨c,hc,esc⟩ := exists_escape_of_tip_events G dpos cap rs I L (fun c hc ↦ (ok c hc).2) pos lower
  exact transfer_good_tips G dpos cap (ok c hc).1 esc

theorem IsTwoVertexShore.simultaneousEscape [DecidableEq V] {x y : V} {B : Finset V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1) (conn : G.Connected)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    SimultaneousEscape G D (insert x (insert y B)) x y :=
  shore.simultaneousEscape_of_tail_control G noShore dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat)

/-- Once the original shore supplies two paths with gap one or two, the
external escape hypothesis of the gadget is discharged in the ambient graph. -/
theorem IsTwoVertexShore.hasEscapeArcs_of_gap [DecidableEq V] {x y : V} {B : Finset V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1) (conn : G.Connected)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath) {s : ℕ} (step : s = 1 ∨ s = 2)
    (len : q.length = p.length + s)
    (interior : ∀ z, z ∈ p.support ∨ z ∈ q.support → z ≠ x → z ≠ y → z ∈ B) :
    HasEscapeArcs G D := by
  have inside (z) (hz : z ∈ p.support ∨ z ∈ q.support) : z ∈ insert x (insert y B) := by
    by_cases hx : z = x
    · simp [hx]
    by_cases hy : z = y
    · simp [hy]
    simp [interior z hz hx hy]
  refine ⟨{s}, singleton_nonempty _, by simpa using step, fun t ht ↦ ?_⟩
  obtain rfl := mem_singleton.mp ht
  exact ⟨by omega, _, x, y, p, q, hp, hq, fun z h ↦ inside z (Or.inl h),
    fun z h ↦ inside z (Or.inr h), len,
    shore.simultaneousEscape G noShore conn dpos cap hn hlt heat⟩

/-- The finite shore of size two now supplies the complete escape gadget,
including both internal paths and positive external escape. -/
theorem IsTwoVertexShore.hasEscapeArcs_of_card_two [DecidableEq V] {x y : V} {B : Finset V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1) (conn : G.Connected)
    (two : B.card = 2) (degrees : ∀ u ∈ B, 3 ≤ G.degree u)
    {D : ℕ} (dpos : 0 < D) (cap : ∀ u, G.degree u ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    HasEscapeArcs G D := by
  obtain ⟨p,q,hp,hq,len₂,len₃,inside⟩ := shore.paths_of_card_two two degrees
  exact shore.hasEscapeArcs_of_gap G noShore conn dpos cap hn hlt heat p q hp hq
    (Or.inl rfl) (by omega) inside

end Erdos64.ExpanderExactCycles
