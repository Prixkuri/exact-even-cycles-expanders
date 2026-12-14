import Erdos64.ExpanderIndexedTrims

namespace Erdos64.ExpanderExactCycles
open SimpleGraph Finset
open scoped Classical

private theorem ambient_arms {V : Type*} [Fintype V] {G : SimpleGraph V} (U : Finset V)
    (endpt : Fin 3 → (U : Set V)) (A : ThreeArms (G.induce _) (endpt 0) (endpt 1) (endpt 2)) :
    ∃ p : ∀ i,G.Walk A.center.val (endpt i).val,
      (∀ i,(p i).IsPath) ∧ (∀ i,∀ z ∈ (p i).support,z ∈ U) ∧
      (∀ i j,i ≠ j → ∀ z ∈ (p i).support,z ∈ (p j).support → z = A.center.val) ∧
      ∀ i,(p i).length = (A.arm i).length := by
  let emb := Embedding.induce (G := G) (U : Set V)
  have endpoint (i : Fin 3) : (![endpt 0,endpt 1,endpt 2] i).val = (endpt i).val := by fin_cases i <;> rfl
  let p (i) := ((A.arm i).map emb.toHom).copy rfl (endpoint i)
  have mem {i z} (h : z ∈ (p i).support) : ∃ w ∈ (A.arm i).support,w.val = z := by
    rw [Walk.support_copy,Walk.support_map] at h
    exact List.mem_map.mp h
  refine ⟨p,fun i ↦ (Walk.isPath_copy ..).mpr (Walk.map_isPath_of_injective emb.injective (A.arm_simple i)),?_,?_,?_⟩
  · intro i z h
    obtain ⟨w,_,rfl⟩ := mem h
    exact w.property
  · intro i j ne z hi hj
    obtain ⟨w,hw,rfl⟩ := mem hi
    obtain ⟨v,hv,eq⟩ := mem hj
    have same : v = w := Subtype.ext eq
    exact congrArg Subtype.val (A.arm_meet i j ne w hw (same ▸ hv))
  · intro i
    simp [p]

namespace PackedClosingData
variable {n D P B Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData G D P B Q S)

/-- The route supports retain the decomposition through each chosen trimmed leg. -/
theorem sample_theta (dp : 0 < D) (cap : ∀ x,G.degree x ≤ D) (large : 2 ≤ d.target-2*d.L)
    (seg : ∀ i,d.TrimmedLeg i) :
    ∃ (T : Theta G) (left : ∀ i,G.Walk T.left (seg i).start.val)
        (right : ∀ i,G.Walk (seg i).finish.val T.right),
      (∀ i,∀ z ∈ (left i).support,z ∈ d.initialSet) ∧
      (∀ i,∀ z ∈ (right i).support,z ∈ d.terminalSet) ∧
      (∀ i,(T.route i).support = (((left i).append (seg i).path).append (right i)).support) ∧
      ∀ i j,i ≠ j →
        2*(d.target-2*d.L) ≤ (T.route i).length + (T.route j).length ∧
        (T.route i).length + (T.route j).length ≤ 2*d.target + 11*d.L := by
  let a i := (seg i).start
  let b i := (seg i).finish
  obtain ⟨A,B',hA,hB⟩ := d.connecting_arms dp cap (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  obtain ⟨p,hp,inp,meetp,lenp⟩ := ambient_arms d.initialSet a A
  obtain ⟨q,hq,inq,meetq,lenq⟩ := ambient_arms d.terminalSet b B'
  let r i := (q i).reverse
  have inr i z (h : z ∈ (r i).support) : z ∈ d.terminalSet :=
    inq i z (by simpa [r,Walk.support_reverse] using h)
  obtain ⟨T,e,f,spec⟩ := splice_theta (U := (d.initialSet : Set _)) (W := (d.terminalSet : Set _))
    (Finset.disjoint_coe.mpr d.networks_disjoint) p (fun i ↦ (seg i).path) r hp
    (fun i ↦ (seg i).simple) (fun i ↦ (hq i).reverse) inp inr (fun i ↦ (seg i).contact)
    meetp (fun i j ne z h k ↦ meetq i j ne z (by simpa [r,Walk.support_reverse] using h)
      (by simpa [r,Walk.support_reverse] using k))
    (fun i j ne ↦ d.trimmed_disjoint _ _ ne) (fun i ↦ large.trans (seg i).lower)
  refine ⟨T,fun i ↦ (p i).copy e.symm rfl,fun i ↦ (r i).copy rfl f.symm,?_,?_,?_,?_⟩
  · simpa only [Walk.support_copy] using inp
  · simpa only [Walk.support_copy] using inr
  · intro i
    simpa only [Walk.support_append,Walk.support_copy] using (spec i).1
  · intro i j ne
    have h₁ := (A.arm_pair_length i j ne).trans hA
    have h₂ := (B'.arm_pair_length i j ne).trans hB
    have lower i := (seg i).lower
    have upper i : (seg i).path.length ≤ d.target := by
      rw [(seg i).exact_length]; exact (Nat.sub_le ..).trans (seg i).last_le
    rw [(spec i).2,(spec j).2]
    simp only [r,Walk.length_reverse,lenp,lenq]
    have := lower i
    have := lower j
    have := upper i
    have := upper j
    omega

/-- The actual sampled theta supplies an even seed cycle in the deficit window. -/
theorem sample_even_cycle (dp : 0 < D) (cap : ∀ x,G.degree x ≤ D) (size : 10 ≤ P)
    (evenP : Even P) :
    ∃ h,Even h ∧ HasCycleLength G h ∧ h+3*d.L ≤ P ∧ P ≤ h+18*d.L := by
  have margin : P/10+2*d.L < P/2-7*d.L := d.margin
  have big : 2 ≤ d.target-2*d.L := by change 2 ≤ P/2-7*d.L-2*d.L; omega
  obtain ⟨T,_,_,_,_,_,bounds⟩ := d.sample_theta dp cap big (d.trimmedLeg dp cap)
  obtain ⟨i,j,ne,even,cycle⟩ := exists_even_theta_pair T
  obtain ⟨lo,hi⟩ := bounds i j ne
  change 2*(P/2-7*d.L-2*d.L) ≤ _ at lo
  change _ ≤ 2*(P/2-7*d.L)+11*d.L at hi
  obtain ⟨k,hk⟩ := evenP
  exact ⟨_,even,cycle,by omega,by omega⟩

end PackedClosingData
end Erdos64.ExpanderExactCycles

