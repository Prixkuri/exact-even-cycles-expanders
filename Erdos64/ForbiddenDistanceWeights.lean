import Erdos64.ForbiddenDistances

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph Nonbacktracking SpectralGrowth
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Unnormalized endpoint probability with a factor of two at branching
times whose remaining distance is in R. The dart supplies the incoming edge. -/
noncomputable def weightedHit (Y : Finset V) (R : Finset ℕ) : ℕ → G.Dart → ℝ
  | 0,d => if d.snd ∈ Y then 1 else 0
  | k+1,d => (if k+1 ∈ R ∧ 3 ≤ G.degree d.snd then 2 else 1) *
      ∑ e, uniformStep G d e * weightedHit Y R k e

theorem weightedHit_nonneg (Y : Finset V) (R : Finset ℕ) (k : ℕ) (d : G.Dart) :
    0 ≤ weightedHit G Y R k d := by
  induction k generalizing d with
  | zero => simp [weightedHit]; split <;> norm_num
  | succ k ih =>
    rw [weightedHit]
    apply mul_nonneg (by split <;> norm_num)
    exact Finset.sum_nonneg fun e _ => mul_nonneg (by unfold uniformStep; split <;> positivity) (ih e)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem successful_step (Y : Finset V) {k : ℕ} {d e : G.Dart}
    (step : CanFollow d e) {y : V} (p : G.Walk e.snd y) (hy : y ∈ Y) (len : p.length = k)
    (nb : ∀ i, i+2 ≤ p.length → p.getVert i ≠ p.getVert (i+2))
    (first : 0 < k → p.getVert 1 ≠ e.fst) :
    ∃ y ∈ Y, ∃ q : G.Walk d.snd y, q.length = k+1 ∧
      (∀ i, i+2 ≤ q.length → q.getVert i ≠ q.getVert (i+2)) ∧ q.getVert 1 = e.snd := by
  have joint : d.snd = e.fst := step.1
  let q := Walk.cons (joint.symm ▸ e.adj : G.Adj d.snd e.snd) p
  refine ⟨y,hy,q,by simp [q,len],?_,by simp [q]⟩
  intro i hi
  simp only [q,Walk.length_cons,len] at hi
  cases i with
  | zero => simpa [q,Walk.getVert_cons_succ,joint] using (first (by omega)).symm
  | succ i => exact nb i (by omega)

theorem weightedHit_witness (Y : Finset V) (R : Finset ℕ) (k : ℕ) (d : G.Dart)
    (hit : 0 < weightedHit G Y R k d) :
    ∃ y ∈ Y, ∃ p : G.Walk d.snd y, p.length = k ∧
      (∀ i, i+2 ≤ p.length → p.getVert i ≠ p.getVert (i+2)) ∧
      (0 < k → p.getVert 1 ≠ d.fst) := by
  induction k generalizing d with
  | zero =>
    have inside : d.snd ∈ Y := by by_contra off; simp [weightedHit,off] at hit
    exact ⟨_,inside,.nil,rfl,by simp,by simp⟩
  | succ k ih =>
    rw [weightedHit] at hit
    have sumPos := pos_of_mul_pos_right hit (by split <;> norm_num)
    obtain ⟨e,_,positive⟩ := (Finset.sum_pos_iff_of_nonneg (fun e _ =>
      mul_nonneg (by unfold uniformStep; split <;> positivity) (weightedHit_nonneg G Y R k e))).mp sumPos
    have ep := pos_of_mul_pos_right positive (by unfold uniformStep; split <;> positivity)
    have step : CanFollow d e := by by_contra off; simp [uniformStep,off] at positive
    obtain ⟨y,hy,p,len,nb,first⟩ := ih e ep
    obtain ⟨z,hz,q,l,n,f⟩ := successful_step G Y step p hy len nb first
    refine ⟨z,hz,q,l,n,fun _ eq => step.2 (Dart.ext _ _ (Prod.ext step.1.symm ?_))⟩
    exact f.symm.trans eq

/-- Backward conditioning, equation (2) of the incidence estimate.
At each specified distance the factor two is paid for by the probability
of the unique legal successor that can still reach a marked vertex. -/
theorem weightedHit_le_one (Y : Finset V) (R : Finset ℕ) (minG : ∀ x, 2 ≤ G.degree x)
    (girth : ∀ r ∈ R, 2*r < G.girth)
    (exclude : ∀ r ∈ R, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      ∀ p : G.Walk x y, p.IsPath → p.length ≠ 2*r) (k : ℕ) (d : G.Dart) :
    weightedHit G Y R k d ≤ 1 := by
  induction k generalizing d with
  | zero => simp [weightedHit]; split <;> norm_num
  | succ k ih =>
    rw [weightedHit]
    let term (e : G.Dart) := uniformStep G d e * weightedHit G Y R k e
    have prob (e : G.Dart) : 0 ≤ uniformStep G d e := by unfold uniformStep; split <;> positivity
    have nonneg (e) : 0 ≤ term e := mul_nonneg (prob e) (weightedHit_nonneg G Y R k e)
    have bound (e) : term e ≤ uniformStep G d e := by
      simpa [term] using mul_le_mul_of_nonneg_left (ih e) (prob e)
    change (if _ then _ else _) * (∑ e, term e) ≤ 1
    split_ifs with marked
    · by_cases has : ∃ e, 0 < term e
      · obtain ⟨e,he⟩ := has
        have witness (a : G.Dart) (ha : 0 < term a) :
            ∃ y ∈ Y, ∃ p : G.Walk d.snd y, p.length = k+1 ∧
              (∀ i, i+2 ≤ p.length → p.getVert i ≠ p.getVert (i+2)) ∧ p.getVert 1 = a.snd := by
          have step : CanFollow d a := by by_contra off; simp [term,uniformStep,off] at ha
          obtain ⟨y,hy,p,l,n,f⟩ := weightedHit_witness G Y R k a (pos_of_mul_pos_right ha (prob a))
          exact successful_step G Y step p hy l n f
        obtain ⟨x,hx,p,lp,np,fp⟩ := witness e he
        have off (a : G.Dart) (_ : a ∈ Finset.univ) (ne : a ≠ e) : term a = 0 := by
          apply le_antisymm _ (nonneg a)
          by_contra! ha
          obtain ⟨y,hy,q,lq,nq,fq⟩ := witness a ha
          have same := unique_first_step_of_forbidden_distance (↑Y) (Nat.succ_pos k)
            (girth _ marked.1) (exclude _ marked.1) q p hy hx lq lp nq np
          have joint (f : G.Dart) (h : 0 < term f) : CanFollow d f := by
            by_contra bad; simp [term,uniformStep,bad] at h
          exact ne (Dart.ext _ _ (Prod.ext ((joint a ha).1.symm.trans (joint e he).1)
            (fq.symm.trans (same.trans fp))))
        rw [Finset.sum_eq_single e off (by simp)]
        have step : CanFollow d e := by by_contra bad; simp [term,uniformStep,bad] at he
        have weight := bound e
        rw [uniformStep,if_pos step] at weight
        have deg : (2:ℝ) ≤ (G.degree d.snd - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ G.degree d.snd-1)
        have half := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) deg
        rw [one_div] at half
        linarith
      · have zero (e) : term e = 0 := le_antisymm (not_lt.mp (fun h => has ⟨e,h⟩)) (nonneg e)
        simp [zero]
    · rw [one_mul,← uniformStep_row G minG d]
      exact Finset.sum_le_sum fun e _ => bound e

end Erdos64.FixedOrdinaryGirth
