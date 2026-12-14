import Erdos64.GraphRouting
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.List.ChainOfFn

namespace SimpleGraph

/-- Read the vertices of a cycle graph in modular order. Conversely the
first n vertices of a simple closed walk give a copy of the cycle graph. -/
theorem cycleGraph_isContained_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 < n) :
    cycleGraph n ⊑ G ↔ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  have step (u : Fin (m+3)) : (cycleGraph _).Adj u (u+1) := by
    rw [cycleGraph_adj]
    right
    abel
  constructor
  · rintro ⟨f⟩
    let xs := List.ofFn (f : Fin (m+3) → V)
    have next : xs.IsChain G.Adj := by
      apply List.isChain_ofFn.mpr
      intro i hi
      let u : Fin (m+3) := ⟨i,by omega⟩
      have eq : u+1 = ⟨i+1,hi⟩ := Fin.ext (by simp [u,Fin.val_add, Nat.mod_eq_of_lt hi])
      exact eq ▸ f.toHom.map_adj (step u)
    have wrap : ∀ a ∈ xs.getLast?, ∀ b ∈ xs.head?, G.Adj a b := by
      have non : xs ≠ [] := by intro empty; have := congrArg List.length empty; simp [xs] at this
      rw [List.getLast?_eq_some_getLast non,List.head?_eq_some_head non]
      simp only [Option.mem_some_iff]
      rintro _ rfl _ rfl
      change G.Adj ((List.ofFn _).getLast _) ((List.ofFn _).head _)
      rw [List.getLast_ofFn_succ,List.head_ofFn]
      simpa using f.toHom.map_adj (step (Fin.last (m+2)))
    have h := Erdos64.HighEvenGirth.cycle_of_vertex_list xs next
      (List.nodup_ofFn.mpr f.injective) wrap (by simp [xs])
    simpa [xs] using h
  · rintro ⟨v,p,hp,len⟩
    let f (i : Fin (m+3)) := p.getVert i.val
    have next (u : Fin (m+3)) : G.Adj (f u) (f (u+1)) := by
      have h := p.adj_getVert_succ (i := u.val) (by rw [len]; exact u.isLt)
      by_cases lt : u.val+1 < m+3
      · simpa [f,Fin.val_add,Nat.mod_eq_of_lt lt] using h
      · have last : u.val+1 = m+3 := by have := u.isLt; omega
        simpa [f,Fin.val_add,last,← len] using h
    refine ⟨⟨⟨f,?_⟩,?_⟩⟩
    · intro x y h
      rcases cycleGraph_adj.mp h with a|a
      · exact (sub_eq_iff_eq_add.mp a ▸ (by simpa [add_comm] using (next y).symm))
      · exact (sub_eq_iff_eq_add.mp a ▸ (by simpa [add_comm] using next x))
    · intro x y eq
      exact Fin.ext (hp.getVert_injOn' (by change x.val ≤ p.length-1; rw [len]; omega)
        (by change y.val ≤ p.length-1; rw [len]; omega) eq)

end SimpleGraph
