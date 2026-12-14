import Erdos64.FixedGirthLayerSeeds

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- Moving the starting point of a simple cycle implements addition
of vertex indices modulo the circumference. -/
theorem rotated_cycle_index {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) (i d : ℕ) (hi : i < c.length) (hd : d < c.length) :
    (c.rotate (c.getVert_mem_support i)).getVert d = c.getVert ((i+d)%c.length) := by
  let x := c.getVert i
  have hx : x ∈ c.support := c.getVert_mem_support i
  let pre := c.takeUntil x hx
  let post := c.dropUntil x hx
  have le : pre.length ≤ i := by
    by_contra! late
    exact c.getVert_lt_length_takeUntil_ne hx late rfl
  have lp : pre.length = i := hc.getVert_injOn'
    (by change pre.length ≤ c.length-1; omega) (by change i ≤ c.length-1; omega)
    (c.getVert_length_takeUntil hx)
  have split : pre.append post = c := c.take_spec hx
  have len := congrArg Walk.length split
  rw [Walk.length_append,lp] at len
  change (post.append pre).getVert d = _
  rw [Walk.getVert_append]
  split_ifs with h
  · have p : (i+d)%c.length = i+d := Nat.mod_eq_of_lt (by omega)
    rw [p,← split,Walk.getVert_append,if_neg (by omega),lp,Nat.add_sub_cancel_left]
  · have p : (i+d)%c.length = d-post.length := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [p]
    exact Walk.getVert_takeUntil hx (by change d-post.length ≤ pre.length; omega)

/-- For marked exit positions of sufficient density with no three
consecutive misses, produce actual complementary simple paths and
ambient exit edges at both endpoints. -/
theorem marked_cycle_routes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) {u : ↥D} (c : (G.induce (D : Set V)).Walk u u)
    [NeZero c.length] (cycle : c.IsCycle) (shortest : c.length = (G.induce (D : Set V)).girth)
    (long : 6 ≤ c.length) (B : Finset (ZMod c.length))
    (marks : ∀ x ∈ B, 3 ≤ G.degree (c.getVert x.val).val)
    (dense : 49*c.length ≤ 100*B.card)
    (runs : ∀ x : ZMod c.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) :
    ∃ a w : ↥D, a ≠ w ∧ a ∈ c.support ∧ w ∈ c.support ∧
      (∃ v, G.Adj a.val v ∧ v ∉ c.support.toFinset.image Subtype.val) ∧
      (∃ z, G.Adj w.val z ∧ z ∉ c.support.toFinset.image Subtype.val) ∧
      ∃ p q : (G.induce (D : Set V)).Walk a w, p.IsPath ∧ q.IsPath ∧
        p.support ⊆ c.support ∧ q.support ⊆ c.support ∧ p.length+q.length = c.length ∧
        (p.length = q.length+1 ∨ p.length = q.length+2 ∨ p.length = q.length+4) := by
  obtain ⟨x,hx,d,pos,lt,hy,diff⟩ := adjustable_exit_pair B long dense runs
  let a := c.getVert x.val
  let y := x+(d : ZMod c.length)
  let w := c.getVert y.val
  have ha : a ∈ c.support := c.getVert_mem_support _
  have hw : w ∈ c.support := c.getVert_mem_support _
  have rotation {v : ↥D} (hit : v ∈ c.support) : (c.rotate hit).length = c.length := by
    rw [Walk.rotate,Walk.length_append,add_comm,← Walk.length_append,Walk.take_spec]
  have supp {v : ↥D} (hit : v ∈ c.support) : (c.rotate hit).support.toFinset = c.support.toFinset := by
    ext z
    simp only [List.mem_toFinset,← Walk.mem_verts_toSubgraph,Walk.toSubgraph_rotate]
  have exitAt {v : ↥D} (hit : v ∈ c.support) (deg : 3 ≤ G.degree v.val) :=
    exit_at_shortest_cycle_root G D (c.rotate hit) (cycle.rotate hit) ((rotation hit).trans shortest) deg
  have idx : (c.rotate ha).getVert d = w := by
    rw [rotated_cycle_index c cycle x.val d (ZMod.val_lt _) lt]
    simp [w,y,ZMod.val_add,ZMod.val_natCast_of_lt lt]
  have ne : a ≠ w := by
    intro eq
    have h := (cycle.rotate ha).getVert_injOn' (x₁ := d) (x₂ := 0)
      (by change d ≤ (c.rotate ha).length-1; rw [rotation]; omega)
      (by change 0 ≤ _; omega) (by simpa [idx] using idx.trans eq.symm)
    omega
  obtain ⟨p,q,hp,hq,lenP,lenQ,sp,sq⟩ := complementary_cycle_paths_on_cycle
    (c.rotate ha) (cycle.rotate ha) pos (by rwa [rotation])
  have original : (c.rotate ha).support ⊆ c.support := fun z hz =>
    List.mem_toFinset.mp (supp ha ▸ List.mem_toFinset.mpr hz)
  have paths : p.support ⊆ c.support ∧ q.support ⊆ c.support := ⟨fun _ h => original (sp h),fun _ h => original (sq h)⟩
  have left := exitAt ha (marks x hx)
  have right := exitAt hw (marks y hy)
  rw [supp] at left right
  refine ⟨a,w,ne,ha,hw,left,right,?_⟩
  rw [rotation] at lenQ
  by_cases order : d < c.length-d
  · exact ⟨q.copy rfl idx,p.copy rfl idx,by simpa using hq,by simpa using hp,
      by simpa using paths.2,by simpa using paths.1,by simp; omega,by simp; omega⟩
  · exact ⟨p.copy rfl idx,q.copy rfl idx,by simpa using hp,by simpa using hq,
      by simpa using paths.1,by simpa using paths.2,by simp; omega,by simp; omega⟩

/-- In cases B and C the graph degree hypotheses supply the marks
required by marked_cycle_routes, including the wraparound edge. -/
theorem degree_marks_of_no_adjacent_twos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) {u : ↥D}
    (c : (G.induce (D : Set V)).Walk u u) [NeZero c.length]
    (minimum : ∀ x, 2 ≤ G.degree x)
    (noPair : ∀ x y, G.Adj x y → G.degree x = 2 → G.degree y ≠ 2) :
    ∃ B : Finset (ZMod c.length), (∀ x ∈ B, 3 ≤ G.degree (c.getVert x.val).val) ∧
      49*c.length ≤ 100*B.card ∧ ∀ x : ZMod c.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B := by
  classical
  let B := Finset.univ.filter (fun x : ZMod c.length => 3 ≤ G.degree (c.getVert x.val).val)
  have marked (x : ZMod c.length) : x ∈ B ↔ 3 ≤ G.degree (c.getVert x.val).val := by simp [B]
  have next (x : ZMod c.length) (low : x ∉ B) : x+1 ∈ B := by
    have edge := c.adj_getVert_succ (ZMod.val_lt x)
    have val : (x+1).val = (x.val+1)%c.length := by
      rw [← Nat.cast_one (R := ZMod c.length),← ZMod.natCast_zmod_val x,← Nat.cast_add,ZMod.val_natCast]
      simp
    have eq : c.getVert (x+1).val = c.getVert (x.val+1) := by
      rw [val]
      by_cases h : x.val+1 < c.length
      · rw [Nat.mod_eq_of_lt h]
      · have last : x.val+1 = c.length := by have := ZMod.val_lt x; omega
        simp [last]
    apply (marked _).mpr
    rw [eq]
    have small : G.degree (c.getVert x.val).val = 2 := by
      have h := (marked x).not.mp low
      have := minimum (c.getVert x.val).val
      omega
    have hi : G.degree (c.getVert (x.val+1)).val ≠ 2 := noPair _ _ edge small
    have := minimum (c.getVert (x.val+1)).val
    omega
  let M := Finset.univ \ B
  have sub : M.image (fun x => x+1) ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact next _ (Finset.mem_sdiff.mp hy).2
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at count
  have total : M.card+B.card = c.length := by
    simp [M,Finset.card_sdiff_of_subset (Finset.subset_univ B),ZMod.card,
      Nat.sub_add_cancel (show B.card ≤ c.length by simpa [ZMod.card] using Finset.card_le_univ B)]
  exact ⟨B,fun x hx => (marked x).mp hx,by omega,fun x => (em (x ∈ B)).imp_right (fun hx => Or.inl (next _ hx))⟩

end Erdos64.FixedOrdinaryGirth
