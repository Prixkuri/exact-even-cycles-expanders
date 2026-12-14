import Erdos64.ExpanderConnectingNetworks

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure ThreeArms (G : SimpleGraph V) (x y z : V) where
  center : V
  first : G.Walk center x
  second : G.Walk center y
  third : G.Walk center z
  first_path : first.IsPath
  second_path : second.IsPath
  third_path : third.IsPath
  first_second : ∀ v ∈ first.support,v ∈ second.support → v = center
  first_third : ∀ v ∈ first.support,v ∈ third.support → v = center
  second_third : ∀ v ∈ second.support,v ∈ third.support → v = center
  length_bound : first.length + second.length + third.length < Fintype.card V

/-- Split the first path where the path from the third endpoint first meets it.
The count uses the union of the two supports, counting the meeting point once. -/
theorem exists_three_arms (connected : G.Preconnected) (x y z : V) : Nonempty (ThreeArms G x y z) := by
  classical
  obtain ⟨p₀⟩ := connected x y
  obtain ⟨q₀⟩ := connected z x
  let p := p₀.toPath.val
  let q := q₀.toPath.val
  have hp : p.IsPath := p₀.toPath.property
  have hq : q.IsPath := q₀.toPath.property
  obtain ⟨v,hv,hqv,meet⟩ := q.exists_mem_support_forall_mem_support_imp_eq p.support.toFinset
    ⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support,q.end_mem_support⟩⟩
  have hvp := List.mem_toFinset.mp hv
  let a := p.takeUntil v hvp
  let b := p.dropUntil v hvp
  let c := q.takeUntil v hqv
  have split : a.append b = p := p.take_spec hvp
  have ab : (a.append b).IsPath := split ▸ hp
  have hc : c.IsPath := hq.takeUntil hqv
  have only {t} (h : t ∈ p.support) (k : t ∈ c.support) : t = v :=
    meet _ (List.mem_toFinset.mpr h) k
  refine ⟨⟨v,a.reverse,b,c.reverse,ab.of_append_left.reverse,ab.of_append_right,hc.reverse,?_,?_,?_,?_⟩⟩
  · intro t h k
    by_contra ne
    exact ab.ne_of_mem_support_of_append ne (by simpa [Walk.support_reverse] using h) k rfl
  · intro t h k
    exact only (p.support_takeUntil_subset hvp (by simpa [Walk.support_reverse] using h))
      (by simpa [Walk.support_reverse] using k)
  · intro t h k
    exact only (p.support_dropUntil_subset hvp h) (by simpa [Walk.support_reverse] using k)
  · have inter : p.support.toFinset ∩ c.support.toFinset ⊆ {v} := by
      intro t ht
      obtain ⟨h,k⟩ := mem_inter.mp ht
      simpa using only (List.mem_toFinset.mp h) (List.mem_toFinset.mp k)
    have hi := card_le_card inter
    simp only [card_singleton] at hi
    have count := card_union_add_card_inter p.support.toFinset c.support.toFinset
    have bound := card_le_univ (p.support.toFinset ∪ c.support.toFinset)
    rw [List.toFinset_card_of_nodup hp.support_nodup,List.toFinset_card_of_nodup hc.support_nodup,
      p.length_support,c.length_support] at count
    have len := congrArg Walk.length split
    simp only [Walk.length_append] at len
    simp only [Walk.length_reverse]
    omega

namespace PackedClosingData

variable {n D P B Q : ℕ} {J : SimpleGraph (Fin n)} {S : Finset ℕ}
variable (d : PackedClosingData J D P B Q S)

theorem connecting_arms (dp : 0 < D) (cap : ∀ x,J.degree x ≤ D)
    (a b c : (d.initialSet : Set (Fin n))) (u v w : (d.terminalSet : Set (Fin n))) :
    ∃ (left : ThreeArms (J.induce _) a b c) (right : ThreeArms (J.induce _) u v w),
      left.first.length + left.second.length + left.third.length ≤ 4*d.L ∧
      right.first.length + right.second.length + right.third.length ≤ 7*d.L := by
  obtain ⟨left⟩ := exists_three_arms (d.initial_connected dp cap) a b c
  obtain ⟨right⟩ := exists_three_arms (d.terminal_connected dp cap) u v w
  have hl := left.length_bound
  have hr := right.length_bound
  change _ < Fintype.card ↥d.initialSet at hl
  change _ < Fintype.card ↥d.terminalSet at hr
  rw [Fintype.card_coe] at hl hr
  have := d.initial_card
  have := d.terminal_card
  exact ⟨left,right,by omega,by omega⟩

end PackedClosingData

end Erdos64.ExpanderExactCycles

