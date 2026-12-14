import Erdos64.ExpanderRetainedOccurrences

namespace Erdos64.ExpanderExactCycles

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def successRoots (B s k : ℕ) (I : Finset ℕ) (zs : List V) : Finset V :=
  univ.filter fun u ↦ ∃ j ∈ I, FullArcAtTime G B s (j+k) zs ∧ (zs.drop (j+k)).head? = some u

theorem indicator_sum_le_successRoots_card (B s k : ℕ) (I : Finset ℕ) (zs : List V) :
    ∑ j ∈ I, eventIndicator (FullArcAtTime G B s (j+k) zs) ≤
      ((successRoots G B s k I zs).card : ℝ) := by
  classical
  rw [show (∑ j ∈ I, eventIndicator (FullArcAtTime G B s (j+k) zs)) =
    (((I.filter fun j ↦ FullArcAtTime G B s (j+k) zs).card : ℕ) : ℝ) by simp [eventIndicator]]
  apply Nat.cast_le.mpr
  have sub : (I.filter fun j ↦ FullArcAtTime G B s (j+k) zs) ⊆
      (successRoots G B s k I zs).image (fun u ↦ zs.idxOf u - k) := by
    intro j hj
    obtain ⟨mem,hit⟩ := mem_filter.mp hj
    obtain ⟨u,_,_,head,_,idx,_⟩ := hit.retained
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,j,mem,hit,head⟩,by simp [idx]⟩
  exact (card_le_card sub).trans card_image_le

open private ballFinset mem_ballFinset card_ballFinset_le from Erdos64.ExpanderRootedBallLaws

/-- Greedy selection in the specified order of increments. Repetition in
the request list gives multiple separated occurrences of that increment. -/
theorem pack_success_roots {D B k : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (I : Finset ℕ) (zs : List V) (requests : List ℕ) (forbidden : Finset V)
    (many : ∀ s ∈ requests, forbidden.card + requests.length * rootedBallBound D (B+B) ≤
      (successRoots G B s k I zs).card) :
    ∃ roots : List V,
      List.Forall₂ (fun s u ↦ u ∈ successRoots G B s k I zs) requests roots ∧
      roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v) ∧
      ∀ u ∈ roots, u ∉ forbidden := by
  classical
  induction requests generalizing forbidden with
  | nil => exact ⟨[],.nil,.nil,by simp⟩
  | cons s ss ih =>
    let b := rootedBallBound D (B+B)
    have positive (r) : 0 < rootedBallBound D r := by cases r <;> simp [rootedBallBound]
    have budget := many s (by simp)
    change forbidden.card + (ss.length+1)*b ≤ _ at budget
    have bp : 0 < b := positive _
    rw [Nat.add_mul,Nat.one_mul] at budget
    obtain ⟨u,hu,free⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show forbidden.card < (successRoots G B s k I zs).card by omega)
    let ball := ballFinset G u (B+B)
    have cost : ball.card ≤ b := card_ballFinset_le G cap u _
    obtain ⟨rest,typed,sep,out⟩ := ih (forbidden ∪ ball) (by
      intro t ht
      have h := many t (List.mem_cons_of_mem _ ht)
      change forbidden.card + (ss.length+1)*b ≤ _ at h
      rw [Nat.add_mul,Nat.one_mul] at h
      have union := Finset.card_union_le forbidden ball
      change (forbidden ∪ ball).card + ss.length*b ≤ _
      omega)
    refine ⟨u::rest,.cons hu typed,List.pairwise_cons.mpr ⟨?_,sep⟩,?_⟩
    · intro v hv
      exact lt_of_not_ge (fun close ↦ out v hv (mem_union_right _ (mem_ballFinset.mpr close)))
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact free
      · exact fun mem ↦ out v h (mem_union_left _ mem)

/-- Only the vertices used by the two routes need to be disjoint. The
larger avoidance regions of the witnesses need not lie in these balls. -/
def ArcWitness.routeVertices {u : V} {B s : ℕ} (a : ArcWitness G u B s) : Finset V :=
  a.short.support.toFinset ∪ a.long.support.toFinset

omit [Fintype V] in
theorem ArcWitness.edist_le_of_mem_routes {u x : V} {B s : ℕ} (a : ArcWitness G u B s)
    (mem : x ∈ a.routeVertices G) : G.edist u x ≤ (B : ENat) := by
  have h (p : G.Walk u a.tip) (len : p.length ≤ B) (hx : x ∈ p.support) :
      G.edist u x ≤ (B : ENat) := (p.takeUntil x hx).edist_le.trans
        (by exact_mod_cast (p.length_takeUntil_le hx).trans len)
  have budget := a.length_bound
  rcases mem_union.mp mem with hs | hl
  · exact h a.short (by omega) (List.mem_toFinset.mp hs)
  · exact h a.long (by omega) (List.mem_toFinset.mp hl)

omit [Fintype V] in
theorem ArcWitness.disjoint_routes_of_separated {u v : V} {B s t : ℕ}
    (a : ArcWitness G u B s) (b : ArcWitness G v B t) (sep : ((B+B : ℕ) : ENat) < G.edist u v) :
    Disjoint (a.routeVertices G) (b.routeVertices G) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have left := a.edist_le_of_mem_routes G hx
  have right := b.edist_le_of_mem_routes G hy
  rw [G.edist_comm (u := v) (v := x)] at right
  exact sep.not_ge ((G.edist_triangle (u := u) (v := x) (w := v)).trans
    (by simpa using add_le_add left right))

/-- Every requested occurrence survives on the same prefix, which may be
chosen after observing the trajectory. -/
theorem pack_retained_of_indicator_sums {D B k T : ℕ} (cap : ∀ u,G.degree u ≤ D)
    (I : Finset ℕ) (zs : List V) (requests : List ℕ)
    (early : ∀ j ∈ I, j+k+B ≤ T)
    (many : ∀ s ∈ requests, ((requests.length * rootedBallBound D (B+B) : ℕ) : ℝ) ≤
      ∑ j ∈ I,eventIndicator (FullArcAtTime G B s (j+k) zs)) :
    ∃ roots : List V,
      List.Forall₂ (fun s u ↦ ∃ a : ArcWitness G u B s, ∃ l r : List V,
        chronologicalErase (zs.take (T+1)) = l ++ a.short.support ++ r ∧
        ∀ v ∈ l ++ r, v ∉ a.region) requests roots ∧
      roots.Pairwise (fun u v ↦ ((B+B : ℕ) : ENat) < G.edist u v) := by
  classical
  obtain ⟨roots,typed,sep,_⟩ := pack_success_roots G cap I zs requests ∅ (by
    intro s hs
    simp only [card_empty,zero_add]
    exact Nat.cast_le.mp ((many s hs).trans (indicator_sum_le_successRoots_card G B s k I zs)))
  refine ⟨roots,typed.imp ?_,sep⟩
  intro s u hu
  obtain ⟨j,hj,hit,head⟩ := (mem_filter.mp hu).2
  obtain ⟨v,a,_,hv,_,_,_,keep⟩ := hit.retained
  have vu : v = u := Option.some.inj (hv.symm.trans head)
  subst u
  have bound := early j hj
  have budget := a.length_bound
  have avail : j+k+a.short.support.length ≤ T+1 := by rw [a.short.length_support]; omega
  obtain ⟨l,r,eq,avoid⟩ := keep (T+1-(j+k+a.short.support.length))
  exact ⟨a,l,r,by rwa [Nat.add_sub_of_le avail] at eq,avoid⟩

end Erdos64.ExpanderExactCycles
