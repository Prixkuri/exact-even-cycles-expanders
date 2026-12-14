import Erdos64.ExpanderPortNetwork
import Erdos64.ExpanderFilledCycles

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical
open private sampleMean_mono sampleMean_zero sampleMean_add sampleMean_pairCost pairCost_le
  badPair_le_cost LateMeet from Erdos64.ExpanderEscapeSamples
open private localWalkMean_mono_on_traces localLazyKernel_nonneg from Erdos64.ExpanderEscapeArcs
open private localWalkMean_mul_right from Erdos64.ExpanderShorePaths

variable {V : Type*} (G : SimpleGraph V) [LocallyFinite G] {D : ℕ}

/-- A fixed finite list of independent samples, all rooted in K, with
event probability bounded below uniformly over the common horizon. -/
def UniformPortSamples (D : ℕ) (K : Finset V) (P : List (List V) → Prop) : Prop :=
  ∃ rs : List V, (∀ r ∈ rs, r ∈ K) ∧ ∃ δ > 0, ∀ n,
    δ ≤ sampleMean G D n rs (fun ss ↦ eventIndicator (P ss))

private theorem sampleMean_append (n : ℕ) (rs ts : List V) (f : List (List V) → ℝ) :
    sampleMean G D n (rs ++ ts) f =
      sampleMean G D n rs (fun ss ↦ sampleMean G D n ts (fun ws ↦ f (ss ++ ws))) := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,sampleMean]
    congr 1
    funext x
    exact ih (fun ss ↦ f (x :: ss))

private theorem sampleMean_mul_right (n : ℕ) (rs : List V) (f : List (List V) → ℝ) (z : ℝ) :
    sampleMean G D n rs (fun ss ↦ f ss * z) = sampleMean G D n rs f * z := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    simp only [sampleMean,ih,localWalkMean_mul_right]

theorem UniformPortSamples.combine {K : Finset V} (dpos : 0 < D) (cap : ∀ v, G.degree v ≤ D)
    {P Q R : List (List V) → Prop} (left : UniformPortSamples G D K P)
    (right : UniformPortSamples G D K Q) (join : ∀ ss ws, P ss → Q ws → R (ss ++ ws)) :
    UniformPortSamples G D K R := by
  classical
  obtain ⟨rs,hr,δ,pd,hδ⟩ := left
  obtain ⟨ts,ht,ε,pe,hε⟩ := right
  refine ⟨rs ++ ts,fun r h ↦ (List.mem_append.mp h).elim (hr r) (ht r),
    δ*ε,mul_pos pd pe,fun n ↦ ?_⟩
  rw [sampleMean_append]
  apply (mul_le_mul_of_nonneg_right (hδ n) pe.le).trans
  rw [← sampleMean_mul_right]
  apply sampleMean_mono G dpos cap
  intro ss
  by_cases good : P ss
  · rw [show eventIndicator (P ss) = 1 from if_pos good,one_mul]
    apply (hε n).trans (sampleMean_mono G dpos cap _ _ _ _ ?_)
    intro ws
    by_cases h : Q ws
    · simp [eventIndicator,h,join ss ws good h]
    · simp [eventIndicator,h]; split <;> norm_num
  · rw [show eventIndicator (P ss) = 0 from if_neg good,zero_mul,← sampleMean_zero G D n ts]
    apply sampleMean_mono G dpos cap
    intro ws
    unfold eventIndicator
    split <;> norm_num

theorem UniformPortSamples.early_of_tail_control {K : Finset V} {P : List (List V) → Prop}
    (good : UniformPortSamples G D K P) (dpos : 0 < D)
    (cap : ∀ v, G.degree v ≤ D)
    (control : WalkTailControl G D) :
    ∃ k : ℕ, UniformPortSamples G D K (fun ss ↦ P ss ∧ ss.Pairwise (fun xs ys ↦
      ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) := by
  classical
  obtain ⟨rs,roots,δ,pos,lower⟩ := good
  let N := (rs.length : ℝ)^2
  let ε := δ / (2 * (N+1))
  have hN : 0 ≤ N := sq_nonneg _
  have ep : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨k,tail⟩ := control.meeting ε ep
  refine ⟨k,rs,roots,δ/2,by positivity,fun n ↦ ?_⟩
  let E (ss : List (List V)) := ss.Pairwise (fun xs ys ↦ ¬ LateMeet k xs ys)
  let M := sampleMean G D n rs
  have split : M (fun ss ↦ eventIndicator (P ss)) ≤
      M (fun ss ↦ eventIndicator (P ss ∧ E ss)) + M (fun ss ↦ eventIndicator (¬ E ss)) := by
    rw [← sampleMean_add]
    apply sampleMean_mono G dpos cap
    intro ss
    by_cases p : P ss <;> by_cases e : E ss <;> simp [eventIndicator,p,e]
  have bad : M (fun ss ↦ eventIndicator (¬ E ss)) ≤ N*ε := by
    apply (sampleMean_mono G dpos cap n rs _ _ (badPair_le_cost k)).trans
    rw [sampleMean_pairCost]
    exact pairCost_le rs _ ep.le (fun u v ↦ (tail k le_rfl n n u v).le)
  have scale : ε * (2*(N+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have lb : δ ≤ M (fun ss ↦ eventIndicator (P ss)) := lower n
  change δ/2 ≤ M (fun ss ↦ eventIndicator (P ss ∧ E ss))
  nlinarith

theorem UniformPortSamples.early {K : Finset V} {P : List (List V) → Prop}
    (good : UniformPortSamples G D K P) (conn : G.Connected) (dpos : 0 < D)
    (cap : ∀ v, G.degree v ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t) :
    ∃ k : ℕ, UniformPortSamples G D K (fun ss ↦ P ss ∧ ss.Pairwise (fun xs ys ↦
      ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z)) :=
  good.early_of_tail_control G dpos cap (WalkTailControl.of_geometric G conn dpos cap hn hlt heat)

theorem UniformPortSamples.mono {K : Finset V} {P Q : List (List V) → Prop}
    (s : UniformPortSamples G D K P) (dpos : 0 < D) (cap : ∀ v, G.degree v ≤ D)
    (h : ∀ ss, P ss → Q ss) : UniformPortSamples G D K Q := by
  obtain ⟨rs,roots,δ,pos,lower⟩ := s
  refine ⟨rs,roots,δ,pos,fun n ↦ (lower n).trans (sampleMean_mono G dpos cap _ _ _ _ ?_)⟩
  intro ss
  by_cases p : P ss
  · simp [eventIndicator,p,h ss p]
  · simp [eventIndicator,p]; split <;> norm_num

private def SafeTrace (G : SimpleGraph V) (K S : Finset V) (r : V) (xs : List V) :=
  xs.head? = some r ∧ xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b) ∧
    (∀ z ∈ xs.tail, z ∉ K) ∧ ∀ z ∈ xs, z ∉ S

private theorem safe_block [DecidableEq V] (K S : Finset V) (r : V) (hr : r ∈ K \ S)
    (dpos : 0 < D) (cap : ∀ v, G.degree v ≤ D) {ε : ℝ} (pos : 0 < ε)
    (avoid : ∀ n, ε ≤ singleWalkAvoidMass G D (K ∪ S) r n) (b : ℕ) :
    UniformPortSamples G D K (fun ss ↦ ss.length = b+1 ∧ ∀ xs ∈ ss, SafeTrace G K S r xs) := by
  classical
  have one : UniformPortSamples G D K (fun ss ↦ ss.length = 1 ∧ ∀ xs ∈ ss, SafeTrace G K S r xs) := by
    refine ⟨[r],by simpa using (mem_sdiff.mp hr).1,ε,pos,fun n ↦ (avoid n).trans ?_⟩
    apply localWalkMean_mono_on_traces (localLazyKernel_nonneg G dpos cap)
      (fun a b h ↦ (by simpa [lazySuccessors,eq_comm] using h : a = b ∨ G.Adj a b))
    intro xs _ head chain
    change eventIndicator (∀ z ∈ xs.tail, z ∉ K ∪ S) ≤ eventIndicator _
    by_cases h : ∀ z ∈ xs.tail, z ∉ K ∪ S
    · have safe : SafeTrace G K S r xs := by
        refine ⟨head,chain,fun z hz m ↦ h z hz (mem_union_left _ m),?_⟩
        cases xs with
        | nil => simp
        | cons a ws =>
          obtain rfl : a = r := Option.some.inj head
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact (mem_sdiff.mp hr).2
          · exact fun m ↦ h z hz (mem_union_right _ m)
      rw [show eventIndicator _ = 1 from if_pos h]
      simp [eventIndicator,safe]
    · rw [show eventIndicator _ = 0 from if_neg h]
      unfold eventIndicator
      split <;> norm_num
  induction b with
  | zero => exact one
  | succ b ih =>
    apply ih.combine G dpos cap one
    rintro ss ws ⟨ls,hs⟩ ⟨lw,hw⟩
    exact ⟨by simp [ls,lw],fun x hx ↦ (List.mem_append.mp hx).elim (hs x) (hw x)⟩

open private finite_rootedBall edist_le_of_lazyTrace from Erdos64.ExpanderEscapeArcs

/-- A cut of size at most b meeting all b+1 safe samples must contain
a vertex in a fixed finite ball outside S. The ball is chosen before the
horizon; two of the samples have to hit the same cut vertex. -/
private theorem localized_cut_of_tail_control [DecidableEq V] (K S : Finset V) (r : V) (hr : r ∈ K \ S)
    (dpos : 0 < D) (cap : ∀ v, G.degree v ≤ D)
    (control : WalkTailControl G D)
    {ε : ℝ} (pos : 0 < ε) (avoid : ∀ n, ε ≤ singleWalkAvoidMass G D (K ∪ S) r n) (b : ℕ) :
    ∃ W : Finset V, UniformPortSamples G D K (fun ss ↦
      (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ K) ∧ ∀ T : Finset V, T.card ≤ b →
        (∃ xs ∈ ss, ∀ z ∈ xs, z ∉ S ∪ T) ∨ ∃ a ∈ W, a ∈ T ∧ a ∉ S) := by
  classical
  obtain ⟨k,block⟩ := (safe_block G K S r hr dpos cap pos avoid b).early_of_tail_control G dpos cap control
  refine ⟨(finite_rootedBall G r k).toFinset,block.mono G dpos cap ?_⟩
  rintro ss ⟨⟨len,all⟩,early⟩
  refine ⟨fun xs h ↦ (all xs h).2.2.1,fun T small ↦ ?_⟩
  apply or_iff_not_imp_left.mpr
  intro no
  have hit (i : Fin ss.length) : ∃ z : ↥T, z.val ∈ ss[i.val] := by
    by_contra! miss
    apply no
    have mem := List.getElem_mem (l := ss) i.isLt
    refine ⟨ss[i.val],mem,fun z hz h ↦ ?_⟩
    rcases mem_union.mp h with hs | ht
    · exact (all _ mem).2.2.2 z hz hs
    · exact miss ⟨z,ht⟩ hz
  choose x hx using hit
  have collide : ¬ Function.Injective x := by
    intro inj
    have bound := Fintype.card_le_of_injective x inj
    simp only [Fintype.card_fin,Fintype.card_coe] at bound
    omega
  have ordered : ∃ i j, i < j ∧ x i = x j := by
    simp only [Function.Injective,not_forall] at collide
    obtain ⟨i,j,h,neq⟩ := collide
    rcases lt_or_gt_of_ne neq with lt | gt
    · exact ⟨i,j,lt,h⟩
    · exact ⟨j,i,gt,h.symm⟩
  obtain ⟨i,j,lt,same⟩ := ordered
  obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp (hx i)
  obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp (hx j)
  rw [← same] at ht
  have pair := List.pairwise_iff_getElem.mp early i.val j.val i.isLt j.isLt lt
  have bound : s ≤ k := le_of_not_gt fun late ↦ pair ⟨s,t,(x i).val,Or.inl late,hs,ht⟩
  have safe := all _ (List.getElem_mem (l := ss) i.isLt)
  have dist : G.edist r (x i).val ≤ (k : ℕ) :=
    (edist_le_of_lazyTrace safe.1 safe.2.1 hs).trans (by exact_mod_cast bound)
  exact ⟨_,by simpa [rootedBall] using dist,(x i).property,safe.2.2.2 _ (hx i)⟩


private def DefeatsCut [DecidableEq V] (K S : Finset V) (b : ℕ) (ss : List (List V)) :=
  (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ K) ∧
    ∀ T : Finset V, T.card ≤ b → ∃ xs ∈ ss, ∀ z ∈ xs, z ∉ S ∪ T

/-- A finite family defeats every cut of size at most two, on a single
event whose probability is bounded below at every horizon. A first block
localizes one cut vertex; for each possible vertex attach a fresh block
that already avoids it and handles one fewer remaining cut vertex. -/
theorem finite_samples_no_two_cut_of_tail_control [DecidableEq V] (K : Finset V)
    (dpos : 0 < D) (cap : ∀ v, G.degree v ≤ D)
    (control : WalkTailControl G D)
    (escape : ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ K \ S, ∃ ε > 0,
      ∀ n, ε ≤ singleWalkAvoidMass G D (K ∪ S) r n) :
    UniformPortSamples G D K (fun ss ↦ (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ K) ∧
      ∀ T : Finset V, T.card ≤ 2 → ∃ xs ∈ ss, ∀ z ∈ xs, z ∉ T) := by
  classical
  have solve (b : ℕ) (S : Finset V) (budget : S.card + b ≤ 2) :
      UniformPortSamples G D K (DefeatsCut K S b) := by
    induction b generalizing S with
    | zero =>
      obtain ⟨r,hr,ε,pos,avoid⟩ := escape S (by omega)
      apply (safe_block G K S r hr dpos cap pos avoid 0).mono G dpos cap
      rintro ss ⟨len,all⟩
      refine ⟨fun xs h ↦ (all xs h).2.2.1,fun T small ↦ ?_⟩
      obtain rfl : T = ∅ := card_eq_zero.mp (by omega)
      cases ss with
      | nil => simp at len
      | cons x xs => exact ⟨x,by simp,by simpa using (all x List.mem_cons_self).2.2.2⟩
    | succ b ih =>
      obtain ⟨r,hr,ε,pos,avoid⟩ := escape S (by omega)
      obtain ⟨W,base⟩ := localized_cut_of_tail_control G K S r hr dpos cap control pos avoid (b+1)
      let P (J : Finset V) (ss : List (List V)) :=
        (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ K) ∧ ∀ T : Finset V, T.card ≤ b+1 →
          (∃ xs ∈ ss, ∀ z ∈ xs, z ∉ S ∪ T) ∨ ∃ a ∈ W \ J, a ∈ T ∧ a ∉ S
      have propagate (J : Finset V) : UniformPortSamples G D K (P J) := by
        induction J using Finset.induction_on with
        | empty => simpa [P] using base
        | insert a J _ prev =>
          have count := card_insert_le a S
          have more := ih (insert a S) (by omega)
          apply prev.combine G dpos cap more
          rintro ss ws ⟨sane,old⟩ ⟨safe,extra⟩
          refine ⟨fun xs hx ↦ (List.mem_append.mp hx).elim (sane xs) (safe xs),fun T small ↦ ?_⟩
          rcases old T small with ⟨xs,hx,good⟩ | ⟨z,hz,zt,zs⟩
          · exact Or.inl ⟨xs,List.mem_append_left _ hx,good⟩
          by_cases eq : z = a
          · subst z
            have shrink := card_erase_add_one zt
            obtain ⟨xs,hx,good⟩ := extra (T.erase a) (by omega)
            refine Or.inl ⟨xs,List.mem_append_right _ hx,fun v hv bad ↦ good v hv ?_⟩
            rcases mem_union.mp bad with s | t
            · exact mem_union_left _ (mem_insert_of_mem s)
            · by_cases va : v = a
              · exact mem_union_left _ (mem_insert.mpr (Or.inl va))
              · exact mem_union_right _ (mem_erase.mpr ⟨va,t⟩)
          · exact Or.inr ⟨z,mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h ↦
              (mem_insert.mp h).elim eq (mem_sdiff.mp hz).2⟩,zt,zs⟩
      apply (propagate W).mono G dpos cap
      intro ss h
      simpa [P,DefeatsCut] using h
  apply (solve 2 ∅ (by simp)).mono G dpos cap
  intro ss h
  simpa [DefeatsCut] using h

theorem finite_samples_no_two_cut [DecidableEq V] (K : Finset V) (conn : G.Connected)
    (dpos : 0 < D) (cap : ∀ v, G.degree v ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (escape : ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ K \ S, ∃ ε > 0,
      ∀ n, ε ≤ singleWalkAvoidMass G D (K ∪ S) r n) :
    UniformPortSamples G D K (fun ss ↦ (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ K) ∧
      ∀ T : Finset V, T.card ≤ 2 → ∃ xs ∈ ss, ∀ z ∈ xs, z ∉ T) :=
  finite_samples_no_two_cut_of_tail_control G K dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat) escape

open private sampleMean_mono_valid related_start from Erdos64.ExpanderSampleRoutes

/-- Uniform positive mass for a common sample network supporting all
singletons, rank at least three, and bounded exit times for every usable
pair. The matching system can depend on the samples. -/
theorem positive_common_port_network_of_tail_control [DecidableEq V] {P : Type*} [Fintype P]
    (root : P ↪ V) (dpos : 0 < D)
    (cap : ∀ v, G.degree v ≤ D)
    (control : WalkTailControl G D)
    (each : ∀ r ∈ univ.map root, ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D (univ.map root) r n)
    (escape : ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ univ.map root \ S, ∃ ε > 0,
      ∀ n, ε ≤ singleWalkAvoidMass G D (univ.map root ∪ S) r n) :
    ∃ rs : List V, (∀ r ∈ rs, r ∈ univ.map root) ∧ ∃ k L : ℕ, k < L ∧ ∃ ε > 0, ∀ n, k < n →
      ε ≤ sampleMean G D n rs (fun ss ↦ eventIndicator (
        (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ univ.map root) ∧
        ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z) ∧
        ∃ cut : List V → ℕ,
          let I := samplePorts G root (ss.map fun xs ↦ xs.take (cut xs+1))
          (∀ i, I {i}) ∧ (∃ B, I B ∧ 3 ≤ B.card) ∧ ∀ i j, i ≠ j → InPortTriple I i j →
            RoutedExits G (root i) (root j) (univ.map root \ {root i,root j}) k L ss)) := by
  classical
  let K := univ.map root
  let Q (T : Finset V) (ss : List (List V)) := (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ K) ∧
    (∀ S : Finset V, S.card ≤ 2 → ∃ xs ∈ ss, ∀ z ∈ xs, z ∉ S) ∧
    ∀ r ∈ T, ∃ xs ∈ ss, xs.head? = some r
  have grow (T : Finset V) (sub : T ⊆ K) : UniformPortSamples G D K (Q T) := by
    induction T using Finset.induction_on with
    | empty =>
      apply (finite_samples_no_two_cut_of_tail_control G K dpos cap control escape).mono G dpos cap
      intro ss h
      exact ⟨h.1,h.2,by simp⟩
    | insert a T _ ih =>
      have ha := sub (mem_insert_self a T)
      obtain ⟨ε,pos,avoid⟩ := each a ha
      have one := safe_block G K ∅ a (by simpa using ha) dpos cap pos (by simpa using avoid) 0
      apply (ih (subset_trans (subset_insert ..) sub)).combine G dpos cap one
      rintro ss ws ⟨safe,cover,all⟩ ⟨len,new⟩
      refine ⟨fun xs h ↦ (List.mem_append.mp h).elim (safe xs) (fun hx ↦ (new xs hx).2.2.1),?_,?_⟩
      · intro S small
        obtain ⟨xs,hx,ok⟩ := cover S small
        exact ⟨xs,List.mem_append_left _ hx,ok⟩
      · intro r hr
        rcases mem_insert.mp hr with rfl | ht
        · cases ws with
          | nil => simp at len
          | cons x tail => exact ⟨x,List.mem_append_right _ List.mem_cons_self,(new _ List.mem_cons_self).1⟩
        · obtain ⟨x,hx,head⟩ := all r ht
          exact ⟨x,List.mem_append_left _ hx,head⟩
  obtain ⟨k,rs,roots,δ,pos,good⟩ := (grow K Subset.rfl).early_of_tail_control G dpos cap control
  let ball (r : V) := (finite_rootedBall G r (k+1)).toFinset
  obtain ⟨L,away⟩ := sampleMean_avoid_finite_after_of_tail_bound G dpos cap rs _ pos good
    (K.biUnion ball) (fun ε ep ↦ by
      obtain ⟨L, bound⟩ := control.returnTail _ ε ep
      exact ⟨L, bound L le_rfl⟩)
  refine ⟨rs,roots,k,max (k+1) L,by omega,δ/2,by positivity,fun n long ↦ (away n).trans ?_⟩
  apply sampleMean_mono_valid G dpos cap
  intro ss aligned
  unfold eventIndicator
  split
  · rename_i h
    obtain ⟨⟨⟨safe,cover,all⟩,early⟩,off⟩ := h
    apply le_of_eq
    symm
    apply if_pos
    refine ⟨safe,early,common_sample_port_exits G root ss k _ ?_ ?_ ?_ safe cover ?_ early ?_⟩
    · exact fun xs hx ↦ (related_start aligned hx).choose_spec.2.2.2
    · intro xs hx
      obtain ⟨r,hr,head,_⟩ := related_start aligned hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp (roots r hr)
      exact ⟨i,head⟩
    · exact fun i ↦ all _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    · intro xs hx
      obtain ⟨_,_,_,len,_⟩ := related_start aligned hx
      omega
    · intro xs hx t z late hit mem
      obtain ⟨pre,hpre,hz⟩ := List.mem_flatten.mp mem
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hpre
      obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp hz
      have small := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hs).1 (List.length_take_le ..)
      rw [List.getElem?_take_of_lt small] at hs
      obtain ⟨r,hr,head,_,chain⟩ := related_start aligned hys
      have dist : G.edist r z ≤ (k+1 : ℕ) := (edist_le_of_lazyTrace head chain hs).trans
        (by exact_mod_cast Nat.le_of_lt_succ small)
      exact off xs hx t z (by omega) hit (mem_biUnion.mpr ⟨r,roots r hr,by simpa [ball,rootedBall] using dist⟩)
  · split <;> norm_num

theorem positive_common_port_network [DecidableEq V] {P : Type*} [Fintype P]
    (root : P ↪ V) (conn : G.Connected) (dpos : 0 < D)
    (cap : ∀ v, G.degree v ≤ D) {ρ : ℝ} (hn : 0 ≤ ρ) (hlt : ρ < 1)
    (heat : ∀ (t : ℕ) u v, localWalkMean (lazySuccessors G) (localLazyKernel G D) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤ ρ ^ t)
    (each : ∀ r ∈ univ.map root, ∃ ε > 0, ∀ n, ε ≤ singleWalkAvoidMass G D (univ.map root) r n)
    (escape : ∀ S : Finset V, S.card ≤ 2 → ∃ r ∈ univ.map root \ S, ∃ ε > 0,
      ∀ n, ε ≤ singleWalkAvoidMass G D (univ.map root ∪ S) r n) :
    ∃ rs : List V, (∀ r ∈ rs, r ∈ univ.map root) ∧ ∃ k L : ℕ, k < L ∧ ∃ ε > 0, ∀ n, k < n →
      ε ≤ sampleMean G D n rs (fun ss ↦ eventIndicator (
        (∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ univ.map root) ∧
        ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧ xs[s]? = some z ∧ ys[t]? = some z) ∧
        ∃ cut : List V → ℕ,
          let I := samplePorts G root (ss.map fun xs ↦ xs.take (cut xs+1))
          (∀ i, I {i}) ∧ (∃ B, I B ∧ 3 ≤ B.card) ∧ ∀ i j, i ≠ j → InPortTriple I i j →
            RoutedExits G (root i) (root j) (univ.map root \ {root i,root j}) k L ss)) :=
  positive_common_port_network_of_tail_control G root dpos cap
    (WalkTailControl.of_geometric G conn dpos cap hn hlt heat) each escape

end Erdos64.ExpanderExactCycles
