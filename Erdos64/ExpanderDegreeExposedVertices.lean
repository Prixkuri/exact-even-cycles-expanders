import Erdos64.ExpanderDegreeBridges
import Erdos64.ExpanderThreeStoppedWalks

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private ballFinset mem_ballFinset from Erdos64.ExpanderRootedBallLaws
open private positiveVolume from Erdos64.ExpanderDegreePairCollisions

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every visited vertex is protected. A whole ball is protected only when
the root satisfies the local degree bound. -/
noncomputable def guardedBall (r D : ℕ) (x : V) : Finset V :=
  if GoodBall G x r D then ballFinset G x r else {x}

omit [Nonempty V] in
theorem mem_guardedBall {r D : ℕ} {x y : V} :
    y ∈ guardedBall G r D x ↔
      y = x ∨ (GoodBall G x r D ∧ G.edist x y ≤ (r : ENat)) := by
  by_cases good : GoodBall G x r D
  · rw [guardedBall,if_pos good,mem_ballFinset]
    simp only [good,true_and]
    exact ⟨Or.inr,fun h ↦ h.elim (fun e ↦ by subst y; simp) id⟩
  · simp [guardedBall,good]

noncomputable def guardedVertices (r D : ℕ) (zs : List V) : Finset V :=
  zs.toFinset.biUnion (guardedBall G r D)

omit [Nonempty V] in
theorem mem_guardedVertices {r D : ℕ} {zs : List V} {y : V} :
    y ∈ guardedVertices G r D zs ↔ ∃ x ∈ zs, y ∈ guardedBall G r D x := by
  simp [guardedVertices]

noncomputable def degreeExposedVertices (r D : ℕ) (p q xs ys zs : List V) : Finset V :=
  (p ++ q).toFinset ∪ guardedVertices G r D (xs ++ ys ++ zs)

omit [Nonempty V] in
theorem sum_vertex_mass_union_le (π : V → ℝ) (nn : ∀ u,0 ≤ π u) (S T : Finset V) :
    (∑ u ∈ S ∪ T,π u) ≤ (∑ u ∈ S,π u) + (∑ u ∈ T,π u) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun u _ ↦ nn u)

omit [Nonempty V] in
theorem toFinset_vertex_mass_le (π : V → ℝ) (nn : ∀ u,0 ≤ π u) (zs : List V) :
    (∑ u ∈ zs.toFinset,π u) ≤ (zs.map π).sum := by
  induction zs with
  | nil => simp
  | cons x xs ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons,← singleton_union]
    exact (sum_vertex_mass_union_le π nn {x} xs.toFinset).trans
      (by rw [sum_singleton]; exact add_le_add_left ih _)

theorem guardedVertices_mass_le (mind : ∀ u,3 ≤ G.degree u) (r D : ℕ) (zs : List V) :
    let π := degreeMass G
    let c := rootedBallBound D r * ((D : ℝ)/(3*Fintype.card V))
    (∑ u ∈ guardedVertices G r D zs,π u) ≤ (zs.map (fun x ↦ π x + c)).sum := by
  intro π c
  have ν := positiveVolume G mind
  have nn (u) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) ν.le
  have cNN : 0 ≤ c := by dsimp [c]; positivity
  have block (u) : ∑ v ∈ guardedBall G r D u,π v ≤ π u+c := by
    unfold guardedBall
    split
    · rename_i good
      exact (degree_good_ball_mass G mind good).trans (le_add_of_nonneg_left (nn u))
    · rw [sum_singleton]
      exact le_add_of_nonneg_right cNN
  induction zs with
  | nil => simp [guardedVertices]
  | cons u zs ih =>
    rw [guardedVertices,List.toFinset_cons,biUnion_insert,List.map_cons,List.sum_cons]
    exact (sum_vertex_mass_union_le π nn _ _).trans (add_le_add (block u) ih)

theorem degreeExposedVertices_mass_le (mind : ∀ u,3 ≤ G.degree u) (r D m T : ℕ)
    (p q xs ys zs : List V) :
    let π := degreeMass G
    let c := rootedBallBound D r * ((D : ℝ)/(3*Fintype.card V))
    (∑ u ∈ degreeExposedVertices G r D p q (stoppedPrefix m T xs) (stoppedPrefix m T ys)
      (stoppedPrefix m T zs),π u) ≤ ((p.map π).sum + (q.map π).sum) +
        ((xs.map (fun x ↦ π x+c)).sum + (ys.map (fun x ↦ π x+c)).sum + (zs.map (fun x ↦ π x+c)).sum) := by
  intro π c
  have ν := positiveVolume G mind
  have nn (u) : 0 ≤ π u := div_nonneg (Nat.cast_nonneg _) ν.le
  have cNN : 0 ≤ c := by dsimp [c]; positivity
  have pref (s : List V) : ((stoppedPrefix m T s).map (fun x ↦ π x+c)).sum ≤
      (s.map (fun x ↦ π x+c)).sum := by
    let n := erasedStop s m T + 1
    have rest : 0 ≤ ((s.drop n).map (fun x ↦ π x+c)).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
      exact add_nonneg (nn u) cNN
    change ((s.take n).map (fun x ↦ π x+c)).sum ≤ _
    conv_rhs => rw [← List.take_append_drop n s,List.map_append,List.sum_append]
    exact le_add_of_nonneg_right rest
  unfold degreeExposedVertices
  apply (sum_vertex_mass_union_le π nn _ _).trans
  apply add_le_add
  · simpa only [List.map_append,List.sum_append] using toFinset_vertex_mass_le π nn (p++q)
  · apply (guardedVertices_mass_le G mind r D _).trans
    simp only [List.map_append,List.sum_append]
    linarith [pref xs,pref ys,pref zs]

end Erdos64.ExpanderDegreeMoments
