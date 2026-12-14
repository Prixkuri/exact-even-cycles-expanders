import Erdos64.FixedGirthAttachCenters

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k R : ℕ}

/-- A lead includes its contact vertex, so disjoint leads have distinct
contacts even when their target center is the same. -/
structure CenterLead (E : ChainEnd G k R) (T : Finset V) where
  contact : ↥T
  path : G.Walk E.root.val contact.val
  simple : path.IsPath
  first : ∀ x ∈ path.support, x ∈ T → x = contact.val

/-- Attach all terminals while protecting all old leads and all unused
reservoirs. Y i is the union of protected reservoirs for terminal i.
The small deletion set begins with all chain cores. -/
theorem attach_center_family {I : Type*} [Fintype I] (E : I → ChainEnd G k R)
    (T Y : I → Finset V) (H cores : Finset V) (b j h : ℕ) (K : ℝ)
    (hb : 0 < b) (hK : 1 ≤ K) (non : H.Nonempty) :
    let s := scale H.card
    let gap := 1000*b*j*(j+2)
    let L := 2*(gap+h*⌈200*(b:ℝ)*s^2⌉₊)+2*R
    let zMax := cores.card+Fintype.card I*(L+1)
    2000*K*b ≤ s → s^44 ≤ (2:ℝ)^j → s^40 ≤ k → H.card < 2*2^h →
    (zMax : ℝ) ≤ K*s^12 → (∀ i, ((zMax+(Y i).card : ℕ):ℝ) ≤ K*s^40) →
    (∀ i, k ≤ (T i).card ∧ (E i).verts ⊆ H ∧ T i ⊆ H ∧ Disjoint (E i).verts (T i)) →
    (∀ i i', i ≠ i' → (E i').verts ⊆ Y i) →
    (∀ i, Disjoint (E i).verts (regionBall G H (Y i) gap) ∧
      Disjoint (T i) (regionBall G H (Y i) gap)) →
    (∀ i, Y i ⊆ H) →
    (∀ S ⊆ H, S.Nonempty → S.card < 2^j →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/s^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) →
    ∃ F : ∀ i, CenterLead (E i) (T i),
      (∀ i, (F i).path.length ≤ L ∧ Disjoint (F i).path.support.toFinset (Y i) ∧
        ∀ x ∈ (F i).path.support, x ∈ (E i).verts ∨ x ∈ H \ (cores ∪ Y i)) ∧
      ∀ i i', i ≠ i' → Disjoint (F i).path.support.toFinset (F i').path.support.toFinset := by
  classical
  intro s gap L zMax large target size depth small total valid others far within localExp globalExp
  let Good (i : I) (f : CenterLead (E i) (T i)) := f.path.length ≤ L ∧
    Disjoint f.path.support.toFinset (Y i) ∧
    ∀ x ∈ f.path.support, x ∈ (E i).verts ∨ x ∈ H \ (cores ∪ Y i)
  have build (i : I) (U : Finset V) (budget : U.card ≤ Fintype.card I*(L+1))
      (safe : Disjoint (E i).verts U) :
      ∃ f : CenterLead (E i) (T i), Good i f ∧ Disjoint f.path.support.toFinset U := by
    let Z := cores ∪ U
    have bound : Z.card ≤ zMax := (Finset.card_union_le ..).trans (Nat.add_le_add_left budget _)
    have big := (Finset.card_union_le Z (Y i)).trans (Nat.add_le_add_right bound _)
    have avoid (S : Finset V) (off : Disjoint S (regionBall G H (Y i) gap)) :
        Disjoint (regionBall G (H \ Z) S gap) (Y i) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have near := regionBall_mono_allowed G Finset.sdiff_subset S gap hx
      let v : ↥H := ⟨x,within i hy⟩
      obtain ⟨a,ha,p,len⟩ := walk_to_regionBall G H S gap v near
      have start : v.val ∈ regionBall G H (Y i) 0 := Finset.mem_inter.mpr ⟨hy,v.property⟩
      have reached := regionBall_follow_walk G H (Y i) p.reverse 0 start
      exact Finset.disjoint_left.mp off ha (regionBall_mono G _ _ len (by simpa using reached))
    obtain ⟨v,hv,p,simple,len,contact,loc⟩ := attach_root_to_center (E i) (T i) H Z (Y i) b j h K
      hb hK non large (le_trans (by exact_mod_cast bound) small) (le_trans (by exact_mod_cast big) (total i))
      target size (valid i).1 (valid i).2.1 (valid i).2.2.1 (valid i).2.2.2 (by
        intro S mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · exact avoid _ (far i).1
        · exact avoid _ (far i).2) localExp globalExp depth
    have dY : Disjoint (E i).verts (Y i) := by
      apply (far i).1.mono_right
      have eq : regionBall G H (Y i) 0 = Y i := Finset.inter_eq_left.mpr (within i)
      exact eq.ge.trans (regionBall_mono G _ _ (Nat.zero_le _))
    refine ⟨⟨⟨v,hv⟩,p,simple,contact⟩,⟨len,Finset.disjoint_left.mpr ?_,?_⟩,Finset.disjoint_left.mpr ?_⟩
    · intro x hx hy
      rcases loc x (List.mem_toFinset.mp hx) with left|right
      · exact Finset.disjoint_left.mp dY left hy
      · exact (Finset.mem_sdiff.mp right).2 (Finset.mem_union_right _ hy)
    · intro x hx
      exact (loc x hx).imp_right (fun h => Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)) h)
    · intro x hx hu
      rcases loc x (List.mem_toFinset.mp hx) with left|right
      · exact Finset.disjoint_left.mp safe left hu
      · exact (Finset.mem_sdiff.mp right).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hu))
  have initialLead (i : I) := build i ∅ (by simp) (by simp)
  have partialFamily (S : Finset I) : ∃ F : ∀ i, CenterLead (E i) (T i),
      (∀ i ∈ S, Good i (F i)) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        Disjoint (F i).path.support.toFinset (F j).path.support.toFinset := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun i => (initialLead i).choose,by simp,by simp⟩
    | @insert i S fresh ih =>
      obtain ⟨F,good,pairs⟩ := ih
      let U := S.biUnion (fun j => (F j).path.support.toFinset)
      have bound : U.card ≤ Fintype.card I*(L+1) := by
        apply Finset.card_biUnion_le.trans
        calc
          _ ≤ ∑ _j ∈ S, (L+1) := Finset.sum_le_sum (fun j hj => by
            rw [List.toFinset_card_of_nodup (F j).simple.support_nodup,Walk.length_support]
            exact Nat.add_le_add_right (good j hj).1 1)
          _ = S.card*(L+1) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ S)
      have safe : Disjoint (E i).verts U := by
        apply Finset.disjoint_left.mpr
        intro x hx hu
        obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hu
        exact Finset.disjoint_left.mp (good j hj).2.1 hit (others j i (fun eq => fresh (eq ▸ hj)) hx)
      obtain ⟨f,gf,off⟩ := build i U bound safe
      let F' := Function.update F i f
      have old {j} (hj : j ∈ S) : F' j = F j := Function.update_of_ne (fun (eq : j = i) => fresh (eq ▸ hj)) ..
      have now : F' i = f := Function.update_self ..
      have sep (j) (hj : j ∈ S) := off.mono_right (show (F j).path.support.toFinset ⊆ U from
        fun x hx => Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)
      refine ⟨F',?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rwa [now]
        · rw [old hj]; exact good j hj
      · intro a ha b hb ne
        rcases Finset.mem_insert.mp ha with ea|oa <;> rcases Finset.mem_insert.mp hb with eb|ob
        · exact (ne (ea.trans eb.symm)).elim
        · subst a; rw [now,old ob]; exact sep b ob
        · subst b; rw [old oa,now]; exact (sep a oa).symm
        · rw [old oa,old ob]; exact pairs a oa b ob ne
  obtain ⟨F,gf,sep⟩ := partialFamily Finset.univ
  exact ⟨F,fun i => gf i (Finset.mem_univ _),fun i j ne => sep i (Finset.mem_univ _) j (Finset.mem_univ _) ne⟩

/-- Different leads reach distinct vertices, including leads assigned
to the same shallow tree. -/
theorem CenterLead.contacts_injective {I : Type*} {E : I → ChainEnd G k R}
    {T : I → Finset V} (F : ∀ i, CenterLead (E i) (T i))
    (sep : ∀ i j, i ≠ j →
      Disjoint (F i).path.support.toFinset (F j).path.support.toFinset) :
    Function.Injective (fun i => (F i).contact.val) := by
  intro i j eq
  change (F i).contact.val = (F j).contact.val at eq
  by_contra ne
  apply Finset.disjoint_left.mp (sep i j ne)
    (List.mem_toFinset.mpr (F i).path.end_mem_support)
  rw [eq]
  exact List.mem_toFinset.mpr (F j).path.end_mem_support

/-- Carry every independent switch choice all the way from one center
contact to the other. The two fixed leads add the same length to every
choice. The localization premises are supplied by attach_center_family
when the deleted cores include this chain. -/
theorem LiveChain.between_contacts (C : LiveChain G k R) {S T : Finset V}
    (a : CenterLead C.left S) (b : CenterLead C.right T)
    (leftLoc : ∀ x ∈ a.path.support, x ∈ C.left.verts ∨ x ∉ C.core)
    (rightLoc : ∀ x ∈ b.path.support, x ∈ C.right.verts ∨ x ∉ C.core)
    (apart : Disjoint a.path.support.toFinset b.path.support.toFinset) :
    AdjustableChain G a.contact.val b.contact.val
      (a.path.support.toFinset ∪ C.core ∪ b.path.support.toFinset)
      (a.path.length + C.base + b.path.length) C.steps := by
  intro s hs
  obtain ⟨p,hp,len,inside⟩ := C.paths s hs
  have first := HighEvenGirth.append_paths a.path.reverse p a.simple.reverse hp (by
    intro x hx hy
    have h := inside x hy
    exact (leftLoc x (by simpa using hx)).elim (C.leftContact x h) (fun no => (no h).elim))
  refine ⟨(a.path.reverse.append p).append b.path,
    HighEvenGirth.append_paths _ _ first b.simple ?_,?_,?_⟩
  · intro x hx hy
    rcases (Walk.mem_support_append_iff ..).mp hx with ha|hc
    · exact (Finset.disjoint_left.mp apart (List.mem_toFinset.mpr (by simpa using ha))
        (List.mem_toFinset.mpr hy)).elim
    · have h := inside x hc
      exact (rightLoc x hy).elim (C.rightContact x h) (fun no => (no h).elim)
  · simp only [Walk.length_append,Walk.length_reverse,len]
    omega
  · intro x hx
    rcases (Walk.mem_support_append_iff ..).mp hx with hx|hb
    · apply Finset.mem_union_left
      rcases (Walk.mem_support_append_iff ..).mp hx with ha|hc
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (by simpa using ha))
      · exact Finset.mem_union_right _ (inside x hc)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hb)

end Erdos64.FixedOrdinaryGirth
