import Erdos64.ExpanderThreeArms

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem no_pole_edge {u v} {p : G.Walk u v} (hp : p.IsPath) (long : 2 ≤ p.length) :
    s(u,v) ∉ p.edges := by
  cases p with
  | nil => simp at long
  | @cons _ x _ e q =>
    have off := (Walk.cons_isPath_iff ..).mp hp
    intro h
    rcases List.mem_cons.mp h with eq | rest
    · have same : v = x := (Sym2.eq_iff.mp eq).elim (fun h ↦ h.2) (fun h ↦ False.elim (e.ne h.1))
      subst x
      have nil := off.1
      have zero : q = .nil := (Walk.isPath_iff_eq_nil _).mp nil
      simp [zero] at long
    · exact off.2 (q.fst_mem_support_of_mem_edges rest)

/-- Three disjoint middle paths with their two families of network arms. -/
theorem splice_theta {U W : Set V} (apart : Disjoint U W)
    {u v : V} {a b : Fin 3 → V}
    (left : ∀ i,G.Walk u (a i)) (mid : ∀ i,G.Walk (a i) (b i)) (right : ∀ i,G.Walk (b i) v)
    (lp : ∀ i,(left i).IsPath) (mp : ∀ i,(mid i).IsPath) (rp : ∀ i,(right i).IsPath)
    (ls : ∀ i,∀ z ∈ (left i).support,z ∈ U) (rs : ∀ i,∀ z ∈ (right i).support,z ∈ W)
    (contact : ∀ i,∀ z ∈ (mid i).support,(z ∈ U → z = a i) ∧ (z ∈ W → z = b i))
    (ll : ∀ i j,i ≠ j → ∀ z ∈ (left i).support,z ∈ (left j).support → z = u)
    (rr : ∀ i j,i ≠ j → ∀ z ∈ (right i).support,z ∈ (right j).support → z = v)
    (mm : ∀ i j,i ≠ j → (mid i).support.Disjoint (mid j).support)
    (long : ∀ i,2 ≤ (mid i).length) :
    ∃ T : Theta G,T.left = u ∧ T.right = v ∧ ∀ i,
      (T.route i).support = (((left i).append (mid i)).append (right i)).support ∧
      (T.route i).length = (left i).length + (mid i).length + (right i).length := by
  let p (i) := ((left i).append (mid i)).append (right i)
  have cross {i j z} (hl : z ∈ (left i).support) (hr : z ∈ (right j).support) : False :=
    Set.disjoint_left.mp apart (ls _ _ hl) (rs _ _ hr)
  have simple i : (p i).IsPath := by
    refine HighEvenGirth.append_paths _ _ ?_ (rp i) ?_
    · exact HighEvenGirth.append_paths _ _ (lp i) (mp i) (fun z h k ↦ (contact i z k).1 (ls i z h))
    · intro z h k
      rcases (Walk.mem_support_append_iff ..).mp h with h | h
      · exact (cross h k).elim
      · exact (contact i z h).2 (rs i z k)
  have lm {i j} (ne : i ≠ j) {z} (h : z ∈ (left i).support) (k : z ∈ (mid j).support) : z = u := by
    have eq := (contact j z k).1 (ls i z h)
    exact ll i j ne z h (eq ▸ (left j).end_mem_support)
  have rm {i j} (ne : i ≠ j) {z} (h : z ∈ (right i).support) (k : z ∈ (mid j).support) : z = v := by
    have eq := (contact j z k).2 (rs i z h)
    exact rr i j ne z h (eq ▸ (right j).start_mem_support)
  have meet i j (ne : i ≠ j) (z) (hi : z ∈ (p i).support) (hj : z ∈ (p j).support) : z = u ∨ z = v := by
    simp only [p,Walk.mem_support_append_iff] at hi hj
    rcases hi with (h | h) | h <;> rcases hj with (k | k) | k
    · exact Or.inl (ll _ _ ne _ h k)
    · exact Or.inl (lm ne h k)
    · exact (cross h k).elim
    · exact Or.inl (lm ne.symm k h)
    · exact (List.disjoint_left.mp (mm i j ne) h k).elim
    · exact Or.inr (rm ne.symm k h)
    · exact (cross k h).elim
    · exact Or.inr (rm ne h k)
    · exact Or.inr (rr _ _ ne _ h k)
  have edges i j (ne : i ≠ j) : (p i).edges.Disjoint (p j).edges := by
    apply List.disjoint_left.mpr
    rintro e
    induction e using Sym2.ind with
    | _ x y =>
      intro h k
      have hx := meet i j ne x ((p i).fst_mem_support_of_mem_edges h) ((p j).fst_mem_support_of_mem_edges k)
      have hy := meet i j ne y ((p i).snd_mem_support_of_mem_edges h) ((p j).snd_mem_support_of_mem_edges k)
      have xy := ((p i).adj_of_mem_edges h).ne
      have big : 2 ≤ (p i).length := by simp only [p,Walk.length_append]; have := long i; omega
      have miss := no_pole_edge (simple i) big
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact xy rfl | exact miss h | exact miss (Sym2.eq_swap .. ▸ h)
  have ne : u ≠ v := fun eq ↦ Set.disjoint_left.mp apart (ls 0 _ (left 0).start_mem_support)
    (eq ▸ rs 0 _ (right 0).end_mem_support)
  exact ⟨⟨u,v,ne,p,simple,edges,meet⟩,rfl,rfl,fun _ ↦ ⟨rfl,by simp [p]⟩⟩

namespace ThreeArms

variable [Fintype V] {x y z : V} (A : ThreeArms G x y z)

def arm (i : Fin 3) : G.Walk A.center (![x,y,z] i) :=
  by
    refine Fin.cases (motive := fun j : Fin 3 ↦ G.Walk A.center (![x,y,z] j)) A.first ?_ i
    intro k
    refine Fin.cases (motive := fun j : Fin 2 ↦ G.Walk A.center (![x,y,z] j.succ)) A.second ?_ k
    intro h
    exact Fin.cases (motive := fun j : Fin 1 ↦ G.Walk A.center (![x,y,z] j.succ.succ)) A.third (fun e ↦ e.elim0) h

theorem arm_simple (i : Fin 3) : (A.arm i).IsPath := by
  fin_cases i <;> first | exact A.first_path | exact A.second_path | exact A.third_path

theorem arm_meet (i j : Fin 3) (ne : i ≠ j) (w : V) (hi : w ∈ (A.arm i).support)
    (hj : w ∈ (A.arm j).support) : w = A.center := by
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact A.first_second w hi hj | exact A.first_third w hi hj | exact A.second_third w hi hj | exact A.first_second w hj hi | exact A.first_third w hj hi | exact A.second_third w hj hi

theorem arm_pair_length (i j : Fin 3) (ne : i ≠ j) :
    (A.arm i).length + (A.arm j).length ≤ A.first.length + A.second.length + A.third.length := by
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | (change A.first.length + A.second.length ≤ _; omega) | (change A.first.length + A.third.length ≤ _; omega) | (change A.second.length + A.first.length ≤ _; omega) | (change A.second.length + A.third.length ≤ _; omega) | (change A.third.length + A.first.length ≤ _; omega) | (change A.third.length + A.second.length ≤ _; omega)

end ThreeArms

end Erdos64.ExpanderExactCycles





