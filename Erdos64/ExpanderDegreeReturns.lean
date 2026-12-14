import Erdos64.ExpanderDegreeHeatLimit

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph Finset ExpanderExactCycles Filter Topology
open scoped Classical
open private localWalkMean_mono_on_traces localWalkMean_const localWalkMean_sum localWalkMean_add
  localWalkMean_vertex_truncate indicator_ge_zero edist_le_of_lazyTrace finite_rootedBall from Erdos64.ExpanderEscapeArcs
open private geometric_tail_le from Erdos64.ExpanderExactCycles

variable {V : Type*} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]

theorem localHalfLazy_row (pos : ∀ u, 0 < G.degree u) (u : V) :
    ∑ v ∈ lazySuccessors G u, localHalfLazy G u v = 1 := by
  rw [lazySuccessors,sum_insert (G.notMem_neighborFinset_self u)]
  have off (v) (hv : v ∈ G.neighborFinset u) : localHalfLazy G u v = 1/(2*(G.degree u : ℝ)) := by
    have edge := (G.mem_neighborFinset u v).mp hv
    simp [localHalfLazy,edge,edge.ne]
  rw [sum_congr rfl off,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
  have nz : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (pos u).ne'
  simp [localHalfLazy]
  field_simp
  ring

theorem localHalfLazy_nonneg (u v : V) : 0 ≤ localHalfLazy G u v := by
  unfold localHalfLazy
  split_ifs <;> positivity

noncomputable def halfAvoid (A : Finset V) (u : V) (n : ℕ) : ℝ :=
  localWalkMean (lazySuccessors G) (localHalfLazy G) n u
    (fun xs ↦ eventIndicator (∀ z ∈ xs.tail, z ∉ A))

/-- A weighted geometric tail for a hit at a positive time, uniform in the horizon. -/
theorem half_hit_le (pos : ∀ u, 0 < G.degree u) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localHalfLazy G) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ^t * Real.sqrt (G.degree v))
    (A : Finset V) (u : V) (R n : ℕ) (far : ∀ z ∈ A, (R : ENat) ≤ G.edist u z) :
    1 - halfAvoid G A u n ≤ (∑ z ∈ A, Real.sqrt (G.degree z)) * (ρ^R/(1-ρ)) := by
  let mean := localWalkMean (lazySuccessors G) (localHalfLazy G) n u
  let visit (z : V) (t : ℕ) (xs : List V) := eventIndicator (xs[t]? = some z)
  have valid a b (hb : b ∈ lazySuccessors G a) : a = b ∨ G.Adj a b := by
    simpa [lazySuccessors, eq_comm] using hb
  have union : mean (fun _ ↦ 1) ≤ mean (fun xs ↦
      eventIndicator (∀ z ∈ xs.tail, z ∉ A) +
        ∑ z ∈ A, ∑ t ∈ range (n + 1), if R ≤ t then visit z t xs else 0) := by
    apply localWalkMean_mono_on_traces (localHalfLazy_nonneg G) valid
    intro xs len head chain
    by_cases safe : ∀ z ∈ xs.tail, z ∉ A
    · simp only [eventIndicator, if_pos safe, le_add_iff_nonneg_right]
      exact sum_nonneg fun z _ ↦ sum_nonneg fun t _ ↦ by split <;> simp [visit, indicator_ge_zero]
    · push_neg at safe
      obtain ⟨z, hz, hzA⟩ := safe
      cases xs with
      | nil => simp at head
      | cons a xs =>
        change z ∈ xs at hz
        obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hz
        have hit : (a :: xs)[i + 1]? = some z := by
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hi, eq]
        have time : i + 1 ∈ range (n + 1) := by simp only [mem_range]; simp at len; omega
        have reach := (far z hzA).trans (edist_le_of_lazyTrace head chain hit)
        have after : R ≤ i + 1 := by exact_mod_cast reach
        have term : 1 ≤ ∑ t ∈ range (n + 1), if R ≤ t then visit z t (a :: xs) else 0 := by
          refine le_trans ?_ (single_le_sum (f := fun t ↦
            if R ≤ t then visit z t (a :: xs) else 0) (fun t _ ↦ ?_) time)
          · simp [after, visit, hit, eventIndicator]
          · dsimp only; split <;> simp [visit, indicator_ge_zero]
        have total := term.trans (single_le_sum (f := fun w ↦
          ∑ t ∈ range (n + 1), if R ≤ t then visit w t (a :: xs) else 0)
          (fun w _ ↦ sum_nonneg fun t _ ↦ by split <;> simp [visit, indicator_ge_zero]) hzA)
        have notSafe : ¬ (∀ w ∈ xs, w ∉ A) := fun h ↦ h z hz hzA
        simpa [eventIndicator, notSafe] using total
  dsimp only [mean] at union
  rw [localWalkMean_const (localHalfLazy_row G pos), localWalkMean_add] at union
  simp_rw [localWalkMean_sum] at union
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  refine union.trans (add_le_add_left ?_ _)
  calc
    _ ≤ ∑ z ∈ A, ∑ t ∈ range (n + 1), if R ≤ t then ρ ^ t * Real.sqrt (G.degree z) else 0 := by
      apply sum_le_sum
      intro z _
      apply sum_le_sum
      intro t ht
      by_cases h : R ≤ t
      · simp only [if_pos h, visit]
        rw [localWalkMean_vertex_truncate (localHalfLazy_row G pos)
          (Nat.le_of_lt_succ (mem_range.mp ht))]
        exact heat t u z
      · simp only [if_neg h, localWalkMean_const (localHalfLazy_row G pos), le_refl]
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro z _
      calc
        _ = (∑ t ∈ range (n+1), if R ≤ t then ρ^t else 0) * Real.sqrt (G.degree z) := by
          rw [sum_mul]; apply sum_congr rfl; intro t _; split_ifs <;> simp
        _ ≤ _ := by
          rw [mul_comm (Real.sqrt _)]
          exact mul_le_mul_of_nonneg_right (geometric_tail_le ρ hn hlt (n+1) R) (Real.sqrt_nonneg _)

private theorem half_avoid_step (pos : ∀ u, 0 < G.degree u) (A : Finset V) {u v : V}
    (edge : G.Adj u v) (out : v ∉ A) (n : ℕ) :
    (1 / (2 * (G.degree u : ℝ))) * halfAvoid G A v n ≤ halfAvoid G A u (n+1) := by
  have valid a b (_ : b ∈ lazySuccessors G a) : True := trivial
  have entry : v ∈ lazySuccessors G u := by simp [lazySuccessors, edge]
  have weight : localHalfLazy G u v = 1 / (2 * (G.degree u : ℝ)) := by
    simp [localHalfLazy, edge, edge.ne]
  unfold halfAvoid
  rw [localWalkMean]
  refine le_trans ?_ (single_le_sum (f := fun w ↦ localHalfLazy G u w *
    localWalkMean (lazySuccessors G) (localHalfLazy G) n w
      (fun xs ↦ eventIndicator (∀ z ∈ (u :: xs).tail, z ∉ A))) (fun w _ ↦ ?_) entry)
  · dsimp only
    rw [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply localWalkMean_mono_on_traces (localHalfLazy_nonneg G) valid
    intro xs _ head _
    cases xs with
    | nil => simp at head
    | cons a xs =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst a
      change eventIndicator (∀ z ∈ xs, z ∉ A) ≤ eventIndicator (∀ z ∈ v :: xs, z ∉ A)
      have eq : (∀ z ∈ v :: xs, z ∉ A) ↔ (∀ z ∈ xs, z ∉ A) := by simp [out]
      rw [propext eq]
  · refine mul_nonneg (localHalfLazy_nonneg G u w) ?_
    rw [← localWalkMean_const (localHalfLazy_row G pos) n w 0]
    exact localWalkMean_mono_on_traces (localHalfLazy_nonneg G) valid
      (fun _ _ _ _ ↦ indicator_ge_zero _)

private theorem half_avoid_prefix (pos : ∀ u, 0 < G.degree u) (A : Finset V) {u v : V}
    (p : G.Walk u v) (avoid : ∀ z ∈ p.support.tail, z ∉ A)
    (tail : ∃ ε > 0, ∀ n, ε ≤ halfAvoid G A v n) :
    ∃ ε > 0, ∀ n, ε ≤ halfAvoid G A u n := by
  induction p with
  | nil => exact tail
  | @cons u w v edge p ih =>
    have out : w ∉ A := avoid w (by simp)
    have rest : ∀ z ∈ p.support.tail, z ∉ A :=
      fun z hz ↦ avoid z (by simpa using List.mem_of_mem_tail hz)
    obtain ⟨ε,hε,h⟩ := ih rest tail
    have pu : (0:ℝ) < G.degree u := by exact_mod_cast pos u
    refine ⟨min 1 ((1/(2*(G.degree u : ℝ)))*ε),lt_min (by norm_num) (by positivity),?_⟩
    intro n
    cases n with
    | zero => simpa [halfAvoid,localWalkMean,eventIndicator] using min_le_left (1:ℝ) ((1/(2*(G.degree u : ℝ)))*ε)
    | succ n =>
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (h n) (by positivity)).trans
        (half_avoid_step G pos A edge out n))

theorem positive_half_escape (pos : ∀ u, 0 < G.degree u) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localHalfLazy G) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ^t * Real.sqrt ((G.degree v : ℝ)/G.degree u))
    (A : Finset V) (u : V)
    (many : Set.Infinite {v | ∃ p : G.Walk u v, ∀ z ∈ p.support.tail, z ∉ A}) :
    ∃ ε > 0, ∀ n, ε ≤ halfAvoid G A u n := by
  have limit := ((tendsto_pow_atTop_nhds_zero_of_lt_one hn hlt).div_const (1-ρ)).const_mul
    (∑ z ∈ A, Real.sqrt (G.degree z))
  rw [zero_div,mul_zero] at limit
  obtain ⟨R,hR⟩ := ((tendsto_order.1 limit).2 (1/2) (by norm_num)).exists
  have finite := A.finite_toSet.biUnion (fun z _ ↦ finite_rootedBall G z R)
  obtain ⟨v,⟨p,avoid⟩,outside⟩ := many.exists_notMem_finite finite
  apply half_avoid_prefix G pos A p avoid
  refine ⟨1/2,by norm_num,fun n ↦ ?_⟩
  have relaxed t x y := (heat t x y).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast pos x : (1:ℝ) ≤ G.degree x)))
    (pow_nonneg hn _))
  have bound := half_hit_le G pos hn hlt relaxed A v R n (fun z hz ↦ by
    have beyond : ¬ G.edist z v ≤ (R : ENat) := fun h ↦ outside (Set.mem_iUnion₂.mpr ⟨z,hz,h⟩)
    rw [G.edist_comm]; exact (lt_of_not_ge beyond).le)
  linarith

/-- A short-cycle root, the finite-shore property, and the escape estimates
belong to one realization of the stationary subsequential limit. -/
theorem exists_degree_escape_limit {α A η h : ℝ} {m : ℕ} (ha : 0 < α) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (k : ℕ → ℕ) (L : DegreeBallLaw), StrictMono k ∧
      (∀ r a, Tendsto (fun i ↦ ballMass (H (k i)) r a) atTop (𝓝 (L.prob r a))) ∧
      ∃ x U G o, RealizesDegreeProfile x U G o ∧ Infinite U ∧ NoFiniteShore G 1 ∧
        RootOnShortCycle G o m ∧ ∃ inst : ∀ v, Fintype (G.neighborSet v), letI := inst
          ∀ (S : Finset U) (v : U),
            Set.Infinite {w | ∃ p : G.Walk v w, ∀ z ∈ p.support.tail, z ∉ S} →
              ∃ ε > 0, ∀ t, ε ≤ halfAvoid G S v t := by
  obtain ⟨k,L,hk,lim,_,x,U,F,o,graph,inf,shore,deg,short,root,loc⟩ :=
    exists_short_cycle_degree_limit ha he H mind mom dense orders conn deleted
  letI (v : U) : Finite (F.neighborSet v) := graph.2.1 v
  letI inst (v : U) : Fintype (F.neighborSet v) := Fintype.ofFinite _
  have pos (v : U) : 0 < F.degree v := by
    have hv := deg v
    rw [Nat.card_eq_fintype_card,F.card_neighborSet_eq_degree] at hv
    omega
  refine ⟨k,L,hk,lim,x,U,F,o,graph,inf,shore,short,inst,?_⟩
  apply positive_half_escape F pos (Real.sqrt_nonneg (degreeRate h)) ?_
  · exact fun t u v ↦ local_half_heat_bound F (fun i ↦ H (k i)) root loc graph.1
      (orders.comp hk.tendsto_atTop) (fun i ↦ mind (k i)) hp (fun i ↦ expand (k i)) t u v (pos u)
  · have hb := degreeRate_bounds hp
    nlinarith [Real.sq_sqrt hb.1.le, Real.sqrt_nonneg (degreeRate h)]

end Erdos64.ExpanderDegreeMoments

