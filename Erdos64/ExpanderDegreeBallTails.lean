import Erdos64.ExpanderDegreeMomentBounds
import Erdos64.ExpanderRootedBallLaws

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def badBall (r B : ℕ) : Finset V :=
  univ.filter fun x ↦ ∃ y, ∃ p : G.Walk x y,p.length ≤ r ∧ B < G.degree y

noncomputable def mass (S : Finset V) := ∑ x ∈ S,degreeMass G x

private theorem first_step {r B : ℕ} {x : V} (hx : x ∈ badBall G (r+1) B) :
    ∃ y ∈ badBall G r B, x = y ∨ G.Adj x y := by
  obtain ⟨y,p,hp,large⟩ := (mem_filter.mp hx).2
  cases p with
  | nil => exact ⟨x,mem_filter.mpr ⟨mem_univ _,x,.nil,by simp,large⟩,Or.inl rfl⟩
  | @cons _ w _ e p =>
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,y,p,by simpa using hp,large⟩,Or.inr e⟩

theorem badBall_step {r B M : ℕ} (mpos : 0 < M) (pos : ∀ x,0 < G.degree x) :
    mass G (badBall G (r+1) B) ≤ mass G (univ.filter fun x ↦ M < G.degree x)
      + (2*M : ℝ)*mass G (badBall G r B) := by
  let S := badBall G r B
  let H := univ.filter fun x ↦ M < G.degree x
  have nn (x) : 0 ≤ degreeMass G x := by unfold degreeMass volume; positivity
  have mm : (0:ℝ) < M := by exact_mod_cast mpos
  have dominate (x) : (if x ∈ badBall G (r+1) B then degreeMass G x else 0) ≤
      (if x ∈ H then degreeMass G x else 0) +
        (2*M : ℝ)*(∑ y ∈ S,degreeMass G x*halfLazy G x y) := by
    have nonneg : 0 ≤ (2*M : ℝ)*(∑ y ∈ S,degreeMass G x*halfLazy G x y) :=
      mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ mul_nonneg (nn _) (halfLazy_nonneg ..))
    by_cases hi : x ∈ H
    · simp only [if_pos hi]
      split_ifs <;> linarith [nn x]
    simp only [if_neg hi,zero_add]
    split_ifs with bad
    · obtain ⟨y,hy,step⟩ := first_step G bad
      have deg : (G.degree x : ℝ) ≤ M := by
        exact_mod_cast (le_of_not_gt (fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩)))
      have prob : 1 ≤ (2*M : ℝ)*halfLazy G x y := by
        rcases step with rfl | e
        · have hm : (1:ℝ) ≤ M := by exact_mod_cast mpos
          simp [halfLazy]; push_cast; linarith
        · have dx : (0:ℝ) < G.degree x := by exact_mod_cast pos x
          simp only [halfLazy,if_neg e.ne,if_pos e,zero_add,one_div]
          rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
          linarith
      have one := single_le_sum (f := fun y ↦ degreeMass G x*halfLazy G x y)
        (fun y _ ↦ mul_nonneg (nn _) (halfLazy_nonneg ..)) hy
      calc
        _ ≤ degreeMass G x*((2*M : ℝ)*halfLazy G x y) := by simpa using mul_le_mul_of_nonneg_left prob (nn x)
        _ = (2*M : ℝ)*(degreeMass G x*halfLazy G x y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left one (by positivity)
    · exact nonneg
  have total := sum_le_sum (s := (univ : Finset V)) (fun x _ ↦ dominate x)
  simp only [← sum_filter,sum_add_distrib,← mul_sum] at total
  simp_rw [mul_sum (s := S)] at total
  rw [Finset.sum_comm (s := (univ : Finset V)) (t := S),sum_congr rfl
    (fun y (_ : y ∈ S) ↦ degreeMass_stationary G pos y)] at total
  simpa [mass,H,S] using total

private theorem choose_cutoff {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) (A : ℝ) :
    ∃ M : ℕ,0 < M ∧ A/(3*(M : ℝ)^α) ≤ ε := by
  obtain ⟨N,hn⟩ := exists_nat_gt ((max 1 (A/(3*ε)))^(1/α))
  have top : 0 < max 1 (A/(3*ε)) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have positive := Real.rpow_pos_of_pos top (1/α)
  have np : 0 < N := by exact_mod_cast positive.trans hn
  have large := Real.rpow_le_rpow positive.le hn.le ha.le
  rw [← Real.rpow_mul top.le,one_div_mul_cancel ha.ne',Real.rpow_one] at large
  have val := (div_le_iff₀ (by positivity : 0 < 3*ε)).mp ((le_max_right ..).trans large)
  refine ⟨N,np,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

/-- The radius and error are fixed before choosing the cutoff; the bound
is uniform over graph orders, including graphs of unbounded maximum degree. -/
theorem uniform_ball_degree_tail {α A : ℝ} (ha : 0 < α) (r : ℕ) :
    ∀ ε : ℝ,0 < ε → ∃ B : ℕ,∀ (n : ℕ) [Nonempty (Fin n)] (G : SimpleGraph (Fin n)),
      (∀ x,3 ≤ G.degree x) → (∑ x,(G.degree x : ℝ)^(1+α) ≤ A*n) →
      mass G (badBall G r B) ≤ ε := by
  induction r with
  | zero =>
    intro ε he
    obtain ⟨B,bp,bound⟩ := choose_cutoff ha he A
    refine ⟨B,?_⟩
    intro n _ G mind mom
    have eq : badBall G 0 B = univ.filter (fun x ↦ (B : ℝ) < G.degree x) := by
      ext x
      simp only [badBall,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨y,p,h,deg⟩
        have same := p.eq_of_length_eq_zero (Nat.le_zero.mp h)
        exact_mod_cast same ▸ deg
      · intro h
        exact ⟨x,.nil,le_rfl,by exact_mod_cast h⟩
    rw [eq]
    exact (stationary_degree_tail G ha (by exact_mod_cast bp) mind (by simpa using mom)).trans bound
  | succ r ih =>
    intro ε he
    obtain ⟨M,mp,cut⟩ := choose_cutoff ha (half_pos he) A
    have mm : (0:ℝ) < M := by exact_mod_cast mp
    obtain ⟨B,good⟩ := ih (ε/(4*M)) (by positivity)
    refine ⟨B,?_⟩
    intro n _ G mind mom
    have tail := stationary_degree_tail G ha mm mind (by simpa using mom)
    have eq : (univ.filter fun x ↦ M < G.degree x) = univ.filter (fun x ↦ (M:ℝ) < G.degree x) := by
      ext x; simp
    have root : mass G (univ.filter fun x ↦ M < G.degree x) ≤ ε/2 := eq ▸ tail.trans cut
    have step := badBall_step G (r := r) (B := B) mp (fun x ↦ by have := mind x; omega)
    have next := (le_div_iff₀ (by positivity : 0 < 4*(M:ℝ))).mp (good n G mind mom)
    linarith

open ExpanderExactCycles
open private ballFinset mem_ballFinset labelRootedGraph labelRootedGraph_iso from Erdos64.ExpanderRootedBallLaws

private theorem local_card_bound (D r : ℕ) (o : V) (safe : o ∉ badBall G r D) :
    (ballFinset G o r).card ≤ rootedBallBound D r := by
  classical
  induction r generalizing o with
  | zero =>
    have eq : ballFinset G o 0 = {o} := by
      ext x
      simp only [mem_ballFinset, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
        mem_singleton]
      exact eq_comm
    simp [eq, rootedBallBound]
  | succ r ih =>
    have sub : ballFinset G o (r + 1) ⊆
        insert o ((G.neighborFinset o).biUnion (fun v ↦ ballFinset G v r)) := by
      intro x hx
      have h := mem_ballFinset.mp hx
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.coe_ne_top _) h)
      have len : p.length ≤ r + 1 := by exact_mod_cast hp.trans_le h
      cases p with
      | nil => exact mem_insert_self _ _
      | cons adj rest =>
        refine mem_insert_of_mem (mem_biUnion.mpr ⟨_, (G.mem_neighborFinset o _).mpr adj, ?_⟩)
        have tail : rest.length ≤ r := by simpa using len
        exact mem_ballFinset.mpr (rest.edist_le.trans (by exact_mod_cast tail))
    calc
      _ ≤ (insert o ((G.neighborFinset o).biUnion fun v ↦ ballFinset G v r)).card :=
        card_le_card sub
      _ ≤ _ := by
        have hu := card_biUnion_le_card_mul (G.neighborFinset o)
          (fun v ↦ ballFinset G v r) (rootedBallBound D r) (fun v hv ↦ ih v (by
            intro bad
            obtain ⟨y,p,hp,large⟩ := (mem_filter.mp bad).2
            have edge := (G.mem_neighborFinset o v).mp hv
            exact safe (mem_filter.mpr ⟨mem_univ _,y,p.cons edge,by simpa using hp,large⟩)))
        have hd := Nat.mul_le_mul_right (rootedBallBound D r)
          (by simpa using (show G.degree o ≤ D from Nat.le_of_not_gt fun h ↦ safe (mem_filter.mpr ⟨mem_univ _,o,.nil,by simp,h⟩)) : (G.neighborFinset o).card ≤ D)
        have hInsert := card_insert_le o ((G.neighborFinset o).biUnion fun v ↦ ballFinset G v r)
        rw [rootedBallBound]
        omega

theorem uniform_finite_ball_models {α A : ℝ} (ha : 0 < α) (r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ,∀ (n : ℕ) [Nonempty (Fin n)] (G : SimpleGraph (Fin n)),
      (∀ x,3 ≤ G.degree x) → (∑ x,(G.degree x : ℝ)^(1+α) ≤ A*n) →
      ∃ E : Finset (Fin n),mass G E ≤ ε ∧ ∀ o ∉ E,∃ m : RootedGraphModel K,
        RootedGraphIso (G.induce (rootedBall G o r)) ⟨o,by simp [rootedBall]⟩ m.2.1 m.2.2 := by
  obtain ⟨D,cut⟩ := uniform_ball_degree_tail (A := A) ha r ε he
  refine ⟨rootedBallBound D r,?_⟩
  intro n _ G mind moment
  refine ⟨badBall G r D,cut n G mind moment,?_⟩
  intro o safe
  letI := Fintype.ofFinite (rootedBall G o r)
  let e : rootedBall G o r ≃ ↥(ballFinset G o r) :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_ballFinset.symm)
  have bound : Fintype.card (rootedBall G o r) ≤ rootedBallBound D r := by
    rw [Fintype.card_congr e,Fintype.card_coe]
    exact local_card_bound G D r o safe
  exact ⟨_,labelRootedGraph_iso _ _ bound⟩

end Erdos64.ExpanderDegreeMoments


