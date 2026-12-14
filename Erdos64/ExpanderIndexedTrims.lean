import Erdos64.ExpanderSplicedTheta

namespace Erdos64.ExpanderExactCycles.PackedClosingData

open SimpleGraph Finset
open scoped Classical
variable {n D P B Q : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData G D P B Q S)

def legAt (i : Fin 3) := ![d.sample.first,d.sample.second,d.sample.third] i

theorem legAt_mem (i : Fin 3) : d.legAt i ∈ d.legs := by
  fin_cases i <;> simp [legAt,legs]

theorem legAt_injective : Function.Injective d.legAt := by
  have pairs : ¬anyPair (fun us vs ↦ hitsAt (range (d.N+1)) (networkNeighborhood G (2*B) us.toFinset) vs) d.sample :=
    fun h ↦ d.avoids (Or.inr (Or.inr (Or.inl h)))
  have diff {xs ys : List (Fin n)} {u} (head : xs.head? = some u)
      (safe : ¬hitsAt (range (d.N+1)) (networkNeighborhood G (2*B) xs.toFinset) ys) : xs ≠ ys := by
    rintro rfl
    exact safe ⟨0,by simp,u,(mem_networkNeighborhood ..).mpr
      ⟨u,List.mem_toFinset.mpr (List.mem_of_mem_head? head),by simp⟩,by simpa [List.head?_eq_getElem?] using head⟩
  have ab := diff d.valid.1.2.1 (fun h ↦ pairs (Or.inl h))
  have ac := diff d.valid.1.2.1 (fun h ↦ pairs (Or.inr (Or.inl h)))
  have bc := diff d.valid.2.1.2.1 (fun h ↦ pairs (Or.inr (Or.inr h)))
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact (ab eq).elim | exact (ac eq).elim | exact (bc eq).elim | exact (ab eq.symm).elim | exact (ac eq.symm).elim | exact (bc eq.symm).elim

structure TrimmedLeg (i : Fin 3) where
  first : ℕ
  last : ℕ
  start : (d.initialSet : Set (Fin n))
  finish : (d.terminalSet : Set (Fin n))
  path : G.Walk start.val finish.val
  simple : path.IsPath
  ordered : first < last
  last_le : last ≤ d.target
  exact_length : path.length = last-first
  lower : d.target-2*d.L ≤ path.length
  support_eq : path.support = ((d.route (d.legAt i)).drop first).take (last-first+1)
  contact : ∀ z ∈ path.support,(z ∈ d.initialSet → z = start.val) ∧ (z ∈ d.terminalSet → z = finish.val)

noncomputable def trimmedLeg (dp : 0 < D) (cap : ∀ x,G.degree x ≤ D) (i : Fin 3) : d.TrimmedLeg i := by
  apply Classical.choice
  obtain ⟨a,b,x,y,p,ab,bt,_,_,hx,hy,simple,len,lower,sp,off⟩ :=
    d.exists_trimmed_path (d.legAt_mem i) dp cap
  refine ⟨⟨a,b,⟨x,hx⟩,⟨y,hy⟩,p,simple,ab,bt,len,lower,sp,?_⟩⟩
  intro z hz
  constructor
  · intro hu
    by_contra ne
    have zy : z ≠ y := fun eq ↦ Finset.disjoint_left.mp d.networks_disjoint hu (eq ▸ hy)
    exact (off z hz ne zy).1 hu
  · intro hw
    by_contra ne
    have zx : z ≠ x := fun eq ↦ Finset.disjoint_left.mp d.networks_disjoint (eq ▸ hx) hw
    exact (off z hz zx ne).2 hw

theorem TrimmedLeg.support_subset {i} (a : d.TrimmedLeg i) : a.path.support ⊆ d.legAt i := by
  rw [a.support_eq]
  exact (List.take_sublist ..).subset.trans ((List.drop_sublist ..).subset.trans
    ((chronologicalErase_sublist _).subset.trans (List.take_sublist ..).subset))

theorem trimmed_disjoint {i j} (a : d.TrimmedLeg i) (b : d.TrimmedLeg j) (ne : i ≠ j) :
    a.path.support.Disjoint b.path.support := by
  have dis := d.legs_disjoint (d.legAt_mem i) (d.legAt_mem j) (fun eq ↦ ne (d.legAt_injective eq))
  exact List.disjoint_left.mpr (fun _ hx hy ↦ List.disjoint_left.mp dis (a.support_subset d hx) (b.support_subset d hy))

end Erdos64.ExpanderExactCycles.PackedClosingData
