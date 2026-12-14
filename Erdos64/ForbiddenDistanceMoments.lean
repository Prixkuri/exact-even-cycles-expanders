import Erdos64.ForbiddenDistanceWeights

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph SpectralGrowth
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Probability of ending in Y after k further transitions, given the incoming dart. -/
noncomputable def hitMass (Y : Finset V) : ℕ → G.Dart → ℝ
  | 0,d => if d.snd ∈ Y then 1 else 0
  | k+1,d => ∑ e, uniformStep G d e * hitMass Y k e

/-- First moment of the number of designated branching times, restricted
to windows whose endpoint lies in Y. -/
noncomputable def branchMoment (Y : Finset V) (R : Finset ℕ) : ℕ → G.Dart → ℝ
  | 0,_ => 0
  | k+1,d => (if k+1 ∈ R ∧ 3 ≤ G.degree d.snd then hitMass G Y (k+1) d else 0) +
      ∑ e, uniformStep G d e * branchMoment Y R k e

private theorem average_affine (d : G.Dart) (x y : G.Dart → ℝ) (a b c : ℝ) :
    c*(a*(∑ e, uniformStep G d e*x e)+b*(∑ e, uniformStep G d e*y e)) =
      ∑ e, uniformStep G d e*(c*(a*x e+b*y e)) := by
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- The tangent inequality for the exponential moment, before normalizing
by the mass of the endpoint event. At a branch the remaining tangent
parameter shifts from t to t−1. -/
theorem weightedHit_tangent (Y : Finset V) (R : Finset ℕ) (k : ℕ) (d : G.Dart) (t : ℝ) :
    Real.exp t*((1-t)*hitMass G Y k d + Real.log 2*branchMoment G Y R k d) ≤
      weightedHit G Y R k d := by
  induction k generalizing d t with
  | zero =>
    by_cases hit : d.snd ∈ Y
    · simp only [weightedHit,hitMass,branchMoment,if_pos hit,mul_one,mul_zero,add_zero]
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add] at h
      simpa [add_neg_cancel,sub_eq_add_neg,add_comm] using h
    · simp [weightedHit,hitMass,branchMoment,hit]
  | succ k ih =>
    let P := uniformStep G d
    let m := hitMass G Y k
    let h := branchMoment G Y R k
    let A := ∑ e, P e*m e
    let B := ∑ e, P e*h e
    let W := ∑ e, P e*weightedHit G Y R k e
    have avg (u : ℝ) : Real.exp u*((1-u)*A+Real.log 2*B) ≤ W := by
      rw [show Real.exp u*((1-u)*A+Real.log 2*B) = _ from
        average_affine G d m h (1-u) (Real.log 2) (Real.exp u)]
      exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih e u)
        (by unfold uniformStep; split <;> positivity)
    by_cases mark : k+1 ∈ R ∧ 3 ≤ G.degree d.snd
    · simp only [branchMoment,weightedHit,if_pos mark,hitMass]
      change Real.exp t*((1-t)*A+Real.log 2*(A+B)) ≤ 2*W
      have est := mul_le_mul_of_nonneg_left (avg (t-Real.log 2)) (by norm_num : (0:ℝ) ≤ 2)
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)] at est
      linarith only [est]
    · simpa only [weightedHit,hitMass,branchMoment,if_neg mark,zero_add,one_mul] using avg t

theorem hitMass_unweighted (Y : Finset V) (k : ℕ) (d : G.Dart) :
    hitMass G Y k d = weightedHit G Y ∅ k d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => simp [hitMass,weightedHit,ih]

private theorem stationary_sum (minG : ∀ v, 2 ≤ G.degree v) (f : G.Dart → ℝ) :
    (∑ d, ∑ e, uniformStep G d e * f e) = ∑ e, f e := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,uniformStep_column G minG,one_mul]

private theorem marked_dart_sum (Y : Finset V) :
    (∑ d : G.Dart, if d.snd ∈ Y then (1:ℝ) else 0) = ∑ v ∈ Y, (G.degree v:ℝ) := by
  let rev : G.Dart ≃ G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  calc
    _ = ∑ d : G.Dart, (if d.fst ∈ Y then (1:ℝ) else 0) :=
      Fintype.sum_equiv rev _ _ (fun _ => rfl)
    _ = ∑ d : G.Dart, ∑ v ∈ Y, (if d.fst = v then (1:ℝ) else 0) := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
        G.dart_fst_fiber_card_eq_degree]

theorem stationary_hitMass (Y : Finset V) (minG : ∀ v, 2 ≤ G.degree v) (k : ℕ) :
    ∑ d, hitMass G Y k d = ∑ v ∈ Y, (G.degree v:ℝ) := by
  induction k with
  | zero => exact marked_dart_sum G Y
  | succ k ih => simpa only [hitMass,stationary_sum G minG] using ih

/-- At a degree-two vertex there is at most one incoming dart from
which a marked endpoint is reachable at the designated distance. -/
theorem incoming_hit_unique (Y : Finset V) {r : ℕ} (pos : 0 < r) (girth : 2*r < G.girth)
    (exclude : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ p : G.Walk x y, p.IsPath → p.length ≠ 2*r)
    (a b : G.Dart) (joint : a.snd = b.snd) (two : G.degree a.snd = 2)
    (ha : 0 < hitMass G Y r a) (hb : 0 < hitMass G Y r b) : a = b := by
  rw [hitMass_unweighted] at ha hb
  obtain ⟨x,hx,p,lp,np,firstA⟩ := weightedHit_witness G Y ∅ r a ha
  obtain ⟨y,hy,q,lq,nq,firstB⟩ := weightedHit_witness G Y ∅ r b hb
  let q' := q.copy joint.symm rfl
  have same := unique_first_step_of_forbidden_distance (↑Y) pos girth exclude p q' hx hy lp
    (by simpa [q'] using lq) np (by simpa [q'] using nq)
  have stepEq : p.getVert 1 = q.getVert 1 := by simpa [q'] using same
  apply Dart.ext _ _ (Prod.ext _ joint)
  by_contra diff
  have na := firstA pos
  have adj := p.adj_getVert_succ (i := 0) (by omega)
  have sub : {p.getVert 1,a.fst,b.fst} ⊆ G.neighborFinset a.snd := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (G.mem_neighborFinset ..).mpr (by simpa using adj)
    · exact (G.mem_neighborFinset ..).mpr a.adj.symm
    · exact (G.mem_neighborFinset ..).mpr (joint ▸ b.adj.symm)
  have card := Finset.card_le_card sub
  simp [na,show p.getVert 1 ≠ b.fst from fun eq => firstB pos (stepEq.symm.trans eq),
    diff,card_neighborFinset_eq_degree,two] at card

/-- Summing over all incoming darts at two-valent vertices costs at most
one unit per vertex, even when the unmarked two-valent vertices are included. -/
theorem two_valent_hit_bound (Y : Finset V) (minG : ∀ v, 2 ≤ G.degree v)
    {r : ℕ} (pos : 0 < r) (girth : 2*r < G.girth)
    (exclude : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ p : G.Walk x y, p.IsPath → p.length ≠ 2*r) :
    (∑ d : G.Dart, if G.degree d.snd = 2 then hitMass G Y r d else 0) ≤
      ((Finset.univ.filter fun v => G.degree v = 2).card : ℝ) := by
  classical
  let T := Finset.univ.filter (fun d : G.Dart => G.degree d.snd = 2 ∧ 0 < hitMass G Y r d)
  have mem (d) : d ∈ T ↔ G.degree d.snd = 2 ∧ 0 < hitMass G Y r d := by simp [T]
  have count : T.card ≤ (Finset.univ.filter fun v => G.degree v = 2).card := by
    apply Finset.card_le_card_of_injOn (fun d : G.Dart => d.snd) (fun d hd => Finset.mem_filter.mpr ⟨by simp,((mem d).mp hd).1⟩)
    intro a ha b hb same
    exact incoming_hit_unique G Y pos girth exclude a b same ((mem a).mp ha).1
      ((mem a).mp ha).2 ((mem b).mp hb).2
  have upper (d) : hitMass G Y r d ≤ 1 := by
    rw [hitMass_unweighted]
    exact weightedHit_le_one G Y ∅ minG (by simp) (by simp) r d
  have nonneg (d) : 0 ≤ hitMass G Y r d := hitMass_unweighted G Y r d ▸ weightedHit_nonneg G Y ∅ r d
  calc
    _ ≤ ∑ d : G.Dart, if d ∈ T then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro d _
      by_cases two : G.degree d.snd = 2
      · by_cases hit : 0 < hitMass G Y r d
        · simpa [two,(mem d).mpr ⟨two,hit⟩] using upper d
        · simp [two,mem,le_antisymm (not_lt.mp hit) (nonneg d)]
      · simp [two,mem]
    _ = T.card := by simp
    _ ≤ _ := by exact_mod_cast count

private theorem branch_total (Y : Finset V) (R : Finset ℕ) (minG : ∀ v, 2 ≤ G.degree v)
    (k : ℕ) :
    (∑ d, branchMoment G Y R (k+1) d) = (if k+1 ∈ R then
      ∑ d : G.Dart, if 3 ≤ G.degree d.snd then hitMass G Y (k+1) d else 0 else 0) +
        ∑ d, branchMoment G Y R k d := by
  by_cases mark : k+1 ∈ R <;> simp [branchMoment, mark,Finset.sum_add_distrib,stationary_sum G minG]

/-- Accumulating the lower bound at each forbidden distance counts
distinct designated times even when the radii are not consecutive. -/
theorem branchMoment_total_lower (Y : Finset V) (R : Finset ℕ) (minG : ∀ v, 2 ≤ G.degree v)
    (two : ∀ v ∈ Y, G.degree v = 2) (positive : ∀ r ∈ R, 0 < r)
    (girth : ∀ r ∈ R, 2*r < G.girth)
    (exclude : ∀ r ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ p : G.Walk x y, p.IsPath → p.length ≠ 2*r)
    (k : ℕ) :
    ((R.filter (· ≤ k)).card:ℝ) *
      (2*Y.card - (Finset.univ.filter fun v => G.degree v = 2).card) ≤
        ∑ d, branchMoment G Y R k d := by
  classical
  induction k with
  | zero =>
    have emp : R.filter (· ≤ 0) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => by
      obtain ⟨mem,le⟩ := Finset.mem_filter.mp hr
      have := positive r mem
      omega)
    rw [emp]
    simp [branchMoment]
  | succ k ih =>
    rw [branch_total G Y R minG]
    by_cases mark : k+1 ∈ R
    · have split : R.filter (· ≤ k+1) = insert (k+1) (R.filter (· ≤ k)) := by
        ext r
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · intro ⟨hr,h⟩; by_cases eq : r = k+1 <;> simp_all <;> omega
        · rintro (rfl|⟨hr,h⟩) <;> simp_all <;> omega
      rw [split,Finset.card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,if_pos mark,add_comm]
      apply add_le_add _ ih
      have mass := stationary_hitMass G Y minG (k+1)
      have size : (∑ v ∈ Y, (G.degree v:ℝ)) = 2*Y.card := by
        rw [Finset.sum_congr rfl (fun v hv => congrArg Nat.cast (two v hv))]
        simp [mul_comm]
      have partition (d : G.Dart) : hitMass G Y (k+1) d =
          (if 3 ≤ G.degree d.snd then hitMass G Y (k+1) d else 0) +
          (if G.degree d.snd = 2 then hitMass G Y (k+1) d else 0) := by
        by_cases eq : G.degree d.snd = 2
        · simp [eq]
        · have hi : 3 ≤ G.degree d.snd := by have := minG d.snd; omega
          simp [hi,eq]
      have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => partition d)
      rw [Finset.sum_add_distrib,mass,size] at eq
      linarith only [eq,two_valent_hit_bound G Y minG (positive _ mark) (girth _ mark) (exclude _ mark)]
    · have same : R.filter (· ≤ k+1) = R.filter (· ≤ k) := by
        ext r
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hr,h⟩
          exact ⟨hr,by have : r ≠ k+1 := fun eq => mark (eq ▸ hr); omega⟩
        · exact fun h => ⟨h.1,by omega⟩
      simpa [same,mark] using ih

/-- The forbidden-distance bound (1). Here `B` counts the unmarked
degree-two vertices and the exponential factor equals 2 to the power −|R|/4. -/
theorem forbidden_distance_mark_bound (Y : Finset V) (R : Finset ℕ) (minG : ∀ v, 2 ≤ G.degree v)
    (two : ∀ v ∈ Y, G.degree v = 2) (positive : ∀ r ∈ R, 0 < r)
    (girth : ∀ r ∈ R, 2*r < G.girth)
    (exclude : ∀ r ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ p : G.Walk x y, p.IsPath → p.length ≠ 2*r) :
    let B := (Finset.univ.filter fun v => G.degree v = 2) \ Y
    (Y.card:ℝ) ≤ max (4*(B.card:ℝ)) (G.edgeFinset.card * Real.exp (-((R.card:ℝ)/4 * Real.log 2))) := by
  classical
  intro B
  by_cases small : Y.card ≤ 4*B.card
  · exact (by exact_mod_cast small : (Y.card:ℝ) ≤ 4*B.card).trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  let k := R.sup id
  let t := (R.card:ℝ)/4 * Real.log 2
  have filt : R.filter (· ≤ k) = R := Finset.filter_eq_self.mpr (fun r hr => Finset.le_sup (f := id) hr)
  have low := branchMoment_total_lower G Y R minG two positive girth exclude k
  rw [filt] at low
  have sub : Y ⊆ Finset.univ.filter (fun v => G.degree v = 2) :=
    fun v hv => Finset.mem_filter.mpr ⟨by simp,two v hv⟩
  have count : B.card + Y.card = (Finset.univ.filter fun v => G.degree v = 2).card :=
    Finset.card_sdiff_add_card_eq_card sub
  have row : (Y.card:ℝ)/2 ≤ 2*Y.card - (Finset.univ.filter fun v => G.degree v = 2).card := by
    have h' : 2*(Finset.univ.filter fun v => G.degree v = 2).card ≤ 3*Y.card := by omega
    have hr : (2:ℝ)*(Finset.univ.filter fun v => G.degree v = 2).card ≤ 3*Y.card := by exact_mod_cast h'
    linarith
  have moment := (mul_le_mul_of_nonneg_left row (Nat.cast_nonneg R.card)).trans low
  have logMoment := mul_le_mul_of_nonneg_left moment (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  have mass := stationary_hitMass G Y minG k
  rw [Finset.sum_congr rfl (fun v hv => congrArg Nat.cast (two v hv))] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat] at mass
  have tangent := Finset.sum_le_sum (s := Finset.univ) (fun d _ =>
    (weightedHit_tangent G Y R k d t).trans (weightedHit_le_one G Y R minG girth exclude k d))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mass] at tangent
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,G.dart_card_eq_twice_card_edges,
    Nat.cast_mul,Nat.cast_ofNat] at tangent
  have inside : 2*(Y.card:ℝ) ≤ (1-t)*(Y.card*2)+Real.log 2*∑ d, branchMoment G Y R k d := by
    dsimp [t]; linarith only [logMoment]
  have result := (mul_le_mul_of_nonneg_left inside (Real.exp_pos t).le).trans tangent
  change (Y.card:ℝ) ≤ G.edgeFinset.card * Real.exp (-t)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos t)]
  linarith only [result]

end Erdos64.FixedOrdinaryGirth
