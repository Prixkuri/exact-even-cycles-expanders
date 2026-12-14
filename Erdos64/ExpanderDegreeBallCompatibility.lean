import Erdos64.ExpanderDegreeBallLaws

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph Finset Filter Topology ExpanderExactCycles
open scoped Classical
open private modelIso modelOf modelOf_iso from Erdos64.ExpanderDegreeBallLaws
open private rootedBallIsoOfIso rootedBallIsoOfIso_root rootedBall_nested from Erdos64.ExpanderRootedBallLaws

private theorem same_code {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {o : V} {p : W} (iso : RootedGraphIso G o H p) :
    Quotient.mk modelIso (modelOf G o) = Quotient.mk modelIso (modelOf H p) := by
  obtain ⟨g,hg⟩ := modelOf_iso G o
  obtain ⟨h,hh⟩ := modelOf_iso H p
  obtain ⟨e,he⟩ := iso
  apply Quotient.sound
  exact ⟨h.comp (e.comp g.symm),by change h (e (g.symm _)) = _; rw [← hg,RelIso.symm_apply_apply,he,hh]⟩

private theorem ball_iso_code {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {o : V} {p : W} (iso : RootedGraphIso G o H p) (s : ℕ) :
    ballCode G o s = ballCode H p s := by
  obtain ⟨e,he⟩ := iso
  letI := Fintype.ofFinite (rootedBall G o s)
  letI := Fintype.ofFinite (rootedBall H p s)
  unfold ballCode
  exact same_code ⟨rootedBallIsoOfIso e he s,rootedBallIsoOfIso_root e he s⟩

noncomputable def restrictCode (s : ℕ) : FiniteRootType → FiniteRootType :=
  Quotient.lift (fun m : FiniteRootModel ↦ ballCode m.2.1 m.2.2 s) (fun _ _ iso ↦ ball_iso_code iso s)

theorem restrict_ballCode {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) {s r : ℕ} (le : s ≤ r) :
    restrictCode s (ballCode G o r) = ballCode G o s := by
  letI := Fintype.ofFinite (rootedBall G o r)
  let a : rootedBall G o r := ⟨o,by simp [rootedBall]⟩
  have iso := modelOf_iso (G.induce (rootedBall G o r)) a
  change ballCode (modelOf _ a).2.1 (modelOf _ a).2.2 s = _
  rw [← ball_iso_code iso]
  letI := Fintype.ofFinite (rootedBall (G.induce (rootedBall G o r)) a s)
  letI := Fintype.ofFinite (rootedBall G o s)
  unfold ballCode
  exact same_code (rootedBall_nested G o le)

/-- Finite portions of the truncation fiber and its complement give upper
bounds on both limiting masses. Their sum has mass one. -/
theorem degree_ball_limit_compatible {n : ℕ → ℕ} [∀ i,Nonempty (Fin (n i))]
    (G : ∀ i,SimpleGraph (Fin (n i))) (mind : ∀ i x,0 < (G i).degree x)
    (f : ℕ → ℕ) (p : ℕ → FiniteRootType → ℝ)
    (nn : ∀ r a,0 ≤ p r a) (total : ∀ r,HasSum (p r) 1)
    (lim : ∀ r a,Tendsto (fun i ↦ ballMass (G (f i)) r a) atTop (𝓝 (p r a)))
    {s r : ℕ} (le : s ≤ r) (a : FiniteRootType) :
    HasSum (fun b ↦ if restrictCode s b = a then p r b else 0) (p s a) := by
  let q (b : FiniteRootType) := if restrictCode s b = a then p r b else 0
  have qnn b : 0 ≤ q b := by dsimp [q]; split <;> first | exact nn _ _ | rfl
  have qle b : q b ≤ p r b := by dsimp [q]; split <;> first | rfl | exact nn _ _
  have summ := Summable.of_nonneg_of_le qnn qle (total r).summable
  have bounds (F : Finset FiniteRootType) :
      (∑ b ∈ F,q b) ≤ p s a ∧ (∑ b ∈ F,(p r b-q b)) ≤ 1-p s a := by
    let T := F.filter fun b ↦ restrictCode s b = a
    let U := F.filter fun b ↦ restrictCode s b ≠ a
    have hb (i : ℕ) :
        (∑ b ∈ T,ballMass (G i) r b) ≤ ballMass (G i) s a ∧
        (∑ b ∈ U,ballMass (G i) r b) + ballMass (G i) s a ≤ 1 := by
      have vp : 0 < volume (G i) := sum_pos (fun x _ ↦ by exact_mod_cast mind i x) univ_nonempty
      have nonneg (x) : 0 ≤ degreeMass (G i) x := div_nonneg (Nat.cast_nonneg _) vp.le
      rw [mass_codes,mass_codes,← degreeMass_sum (G i) vp]
      unfold ballMass
      rw [← sum_add_distrib]
      constructor <;> apply sum_le_sum <;> intro x _
      · simp only [T,mem_filter,restrict_ballCode _ _ le]
        split_ifs <;> first | rfl | exact nonneg _ | tauto
      · simp only [U,mem_filter,restrict_ballCode _ _ le]
        split_ifs <;> simp_all
    constructor
    · change (∑ b ∈ F,if restrictCode s b = a then p r b else 0) ≤ _
      rw [← sum_filter]
      exact le_of_tendsto_of_tendsto (tendsto_finset_sum T (fun b _ ↦ lim r b)) (lim s a)
        (Eventually.of_forall fun i ↦ (hb (f i)).1)
    · have bd := le_of_tendsto ((tendsto_finset_sum U (fun b _ ↦ lim r b)).add (lim s a))
          (Eventually.of_forall fun i ↦ (hb (f i)).2)
      have eq (b) : p r b - q b = if restrictCode s b ≠ a then p r b else 0 := by
        by_cases h : restrictCode s b = a <;> simp [q,h]
      simp_rw [eq]
      rw [← sum_filter]
      linarith
  have up := summ.tsum_le_of_sum_le (fun F ↦ (bounds F).1)
  have rest := ((total r).summable.sub summ).tsum_le_of_sum_le (fun F ↦ (bounds F).2)
  rw [(total r).summable.tsum_sub summ,(total r).tsum_eq] at rest
  have eq : (∑' b,q b) = p s a := by linarith
  exact eq ▸ summ.hasSum

theorem exists_compatible_degree_ball_laws {α A : ℝ} (ha : 0 < α) {n : ℕ → ℕ}
    [∀ i,Nonempty (Fin (n i))] (G : ∀ i,SimpleGraph (Fin (n i)))
    (mind : ∀ i x,3 ≤ (G i).degree x)
    (mom : ∀ i,(∑ x,((G i).degree x : ℝ)^(1+α)) ≤ A*n i) :
    ∃ f : ℕ → ℕ,StrictMono f ∧ ∃ p : ℕ → FiniteRootType → ℝ,
      (∀ r a,0 ≤ p r a) ∧ (∀ r,HasSum (p r) 1) ∧
      (∀ r a,Tendsto (fun i ↦ ballMass (G (f i)) r a) atTop (𝓝 (p r a))) ∧
      ∀ s r,s ≤ r → ∀ a,HasSum (fun b ↦ if restrictCode s b = a then p r b else 0) (p s a) := by
  obtain ⟨f,mono,p,nn,total,lim⟩ := exists_degree_ball_subsequence ha G mind mom
  exact ⟨f,mono,p,nn,total,lim,fun _ _ h a ↦ degree_ball_limit_compatible G
    (fun i x ↦ by have := mind i x; omega) f p nn total lim h a⟩

end Erdos64.ExpanderDegreeMoments


