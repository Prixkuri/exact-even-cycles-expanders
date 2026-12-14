import Erdos64.ExpanderMissingPacked
import Mathlib.Data.List.NodupEquivFin

namespace Erdos64.ExpanderExactCycles

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

open private eraseStep from Erdos64.ExpanderWalkWindows

private theorem eraseStack_sublist (xs stack : List V) :
    (xs.foldl eraseStep stack).Sublist (xs.reverse ++ stack) := by
  induction xs generalizing stack with
  | nil => simp
  | cons v xs ih =>
    have step : (eraseStep stack v).Sublist (v::stack) := by
      unfold eraseStep
      split
      · exact (List.dropWhile_sublist _).cons v
      · rfl
    simpa [List.reverse_cons,List.append_assoc] using
      (ih (eraseStep stack v)).trans (step.append_left xs.reverse)

theorem chronologicalErase_sublist (xs : List V) : (chronologicalErase xs).Sublist xs := by
  simpa [chronologicalErase] using (eraseStack_sublist xs []).reverse

private theorem shift_le_emb (f : ℕ ↪o ℕ) (i d : ℕ) : f i+d ≤ f (i+d) := by
  induction d with
  | zero => simp
  | succ d ih => exact (Nat.succ_le_succ ih).trans (f.strictMono (Nat.lt_succ_self _))

/-- A vertex at position j on an m-edge erased prefix has an occurrence
at time i with enough original steps on each side for the rest of the path. -/
theorem erased_vertex_time {xs : List V} {t m j : ℕ} {x : V}
    (len : (chronologicalErase (xs.take (t+1))).length = m+1)
    (atVertex : (chronologicalErase (xs.take (t+1)))[j]? = some x) :
    ∃ i,j ≤ i ∧ i+(m-j) ≤ t ∧ xs[i]? = some x := by
  let path := chronologicalErase (xs.take (t+1))
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp
    (chronologicalErase_sublist (xs.take (t+1)))
  have jl : j < path.length := (List.getElem?_eq_some_iff.mp atVertex).1
  have ml : m < path.length := by dsimp [path]; omega
  have endTime : f m < (xs.take (t+1)).length := by
    have he := (hf m).symm.trans (List.getElem?_eq_getElem ml)
    exact (List.getElem?_eq_some_iff.mp he).1
  rw [List.length_take] at endTime
  change path.length = m+1 at len
  have jm : j+(m-j) = m := by omega
  have last := shift_le_emb f j (m-j)
  rw [jm] at last
  have fit : f j < t+1 := by omega
  exact ⟨f j, f.strictMono.id_le j,by omega,
    (List.getElem?_take_of_lt fit (l := xs)).symm.trans ((hf j).symm.trans atVertex)⟩

open private ballFinset mem_ballFinset from Erdos64.ExpanderRootedBallLaws

omit [DecidableEq V] in
theorem far_times_separated [Fintype V] (G : SimpleGraph V) {xs : List V} {M L N i j : ℕ}
    (safe : ¬∃ t ∈ range (N+1),lateReturnNearStart G M L (N-t) (xs.drop t))
    (gap : i+L < j) (room : j ≤ N) {x y : V} (hx : xs[i]? = some x) (hy : xs[j]? = some y) :
    (M : ENat) < G.edist x y := by
  by_contra! close
  apply safe
  refine ⟨i,mem_range.mpr (by omega),x,by simpa using hx,j-i,mem_Ioc.mpr ⟨by omega,by omega⟩,
    y,mem_ballFinset.mpr close,?_⟩
  simpa [List.getElem?_drop,show i+(j-i) = j by omega] using hy

/-- A contact of the initial network with the erased path can occur
only among the first L edges. -/
theorem initial_contact_position [Fintype V] (G : SimpleGraph V) (U : Finset V)
    {xs : List V} {L B N t m j : ℕ} {x : V}
    (safe : ¬hitsAt (Ioc L N) (networkNeighborhood G B U) xs) (within : t ≤ N)
    (len : (chronologicalErase (xs.take (t+1))).length = m+1)
    (vertex : (chronologicalErase (xs.take (t+1)))[j]? = some x) (contact : x ∈ U) : j ≤ L := by
  obtain ⟨i,lo,hi,hit⟩ := erased_vertex_time len vertex
  by_contra! late
  apply safe
  exact ⟨i,mem_Ioc.mpr ⟨by omega,by omega⟩,x,(mem_networkNeighborhood ..).2
    ⟨x,contact,by simp⟩,hit⟩

/-- A contact with the extension of this very walk leaves at most L
edges of its erased prefix after the contact. -/
theorem extension_contact_position [Fintype V] (G : SimpleGraph V)
    {xs : List V} {L B N t m j e : ℕ} {x : V}
    (safe : ¬∃ i ∈ range (N+1),lateReturnNearStart G B L (N-i) (xs.drop i))
    (afterStop : t ≤ e) (within : e ≤ N)
    (len : (chronologicalErase (xs.take (t+1))).length = m+1)
    (vertex : (chronologicalErase (xs.take (t+1)))[j]? = some x) (contact : xs[e]? = some x) :
    m-j ≤ L := by
  obtain ⟨i,_,hi,hit⟩ := erased_vertex_time len vertex
  by_contra! far
  have sep := far_times_separated G safe (show i+L < e by omega) within hit contact
  simp at sep

theorem separated_walks_vertices [Fintype V] (G : SimpleGraph V) {xs ys : List V} {M N j : ℕ}
    (safe : ¬hitsAt (range (N+1)) (networkNeighborhood G M xs.toFinset) ys)
    {x y : V} (hx : x ∈ xs) (hy : ys[j]? = some y) (room : j ≤ N) : (M : ENat) < G.edist x y := by
  by_contra! close
  exact safe ⟨j,mem_range.mpr (by omega),y,(mem_networkNeighborhood ..).2
    ⟨x,List.mem_toFinset.mpr hx,close⟩,hy⟩

theorem early_routes_avoid_initial [Fintype V] (G : SimpleGraph V) (U : Finset V)
    {xs : List V} {L B N i s : ℕ} {u : V} (a : ArcWitness G u B s)
    (safe : ¬hitsAt (Ioc L N) (networkNeighborhood G B U) xs)
    (early : L < i) (within : i ≤ N) (start : xs[i]? = some u) :
    Disjoint (a.routeVertices G) U := by
  apply Finset.disjoint_left.mpr
  intro x hx inU
  have near := a.edist_le_of_mem_routes G hx
  rw [G.edist_comm (u := u) (v := x)] at near
  exact safe ⟨i,mem_Ioc.mpr ⟨early,within⟩,u,(mem_networkNeighborhood ..).2 ⟨x,inU,near⟩,start⟩

theorem early_routes_avoid_extension [Fintype V] (G : SimpleGraph V)
    {xs : List V} {L B N i e s : ℕ} {u x : V} (a : ArcWitness G u B s)
    (safe : ¬∃ t ∈ range (N+1),lateReturnNearStart G (2*B) L (N-t) (xs.drop t))
    (gap : i+L < e) (within : e ≤ N) (start : xs[i]? = some u) (ext : xs[e]? = some x) :
    x ∉ a.routeVertices G := by
  intro mem
  have near := a.edist_le_of_mem_routes G mem
  have sep := far_times_separated G safe gap within start ext
  exact sep.not_ge (near.trans (by exact_mod_cast (show B ≤ 2*B by omega)))

/-- Choose the last initial-network contact and first terminal-network
contact. Their intervening segment loses at most L edges at either end. -/
theorem exists_trim_indices (path : List V) (U W : Finset V) {m L : ℕ}
    (gap : 2*L < m) (initial : ∃ x ∈ U,path[0]? = some x)
    (terminal : ∃ x ∈ W,path[m]? = some x)
    (left : ∀ j ≤ m,∀ x ∈ U,path[j]? = some x → j ≤ L)
    (right : ∀ j ≤ m,∀ x ∈ W,path[j]? = some x → m-j ≤ L) :
    ∃ a b : ℕ, a < b ∧ b ≤ m ∧ a ≤ L ∧ m-b ≤ L ∧ m-2*L ≤ b-a ∧
      (∃ x ∈ U,path[a]? = some x) ∧ (∃ x ∈ W,path[b]? = some x) ∧
      ∀ j,a < j → j < b → ∀ x,path[j]? = some x → x ∉ U ∧ x ∉ W := by
  classical
  let A := (range (m+1)).filter fun j ↦ ∃ x ∈ U,path[j]? = some x
  let B := (range (m+1)).filter fun j ↦ ∃ x ∈ W,path[j]? = some x
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),initial⟩⟩
  have hb : B.Nonempty := ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),terminal⟩⟩
  let a := A.max' ha
  let b := B.min' hb
  obtain ⟨ar,ac⟩ := mem_filter.mp (A.max'_mem ha)
  obtain ⟨br,bc⟩ := mem_filter.mp (B.min'_mem hb)
  have am : a ≤ m := Nat.le_of_lt_succ (mem_range.mp ar)
  have bm : b ≤ m := Nat.le_of_lt_succ (mem_range.mp br)
  obtain ⟨x,xU,xat⟩ := ac
  obtain ⟨y,yW,yat⟩ := bc
  have al := left a am x xU xat
  have bl := right b bm y yW yat
  refine ⟨a,b,by omega,bm,al,bl,by omega,⟨x,xU,xat⟩,⟨y,yW,yat⟩,?_⟩
  intro j aj jb v hv
  have jr : j ∈ range (m+1) := mem_range.mpr (by omega)
  exact ⟨fun h ↦ aj.not_ge (A.le_max' j (mem_filter.mpr ⟨jr,v,h,hv⟩)),
    fun h ↦ jb.not_ge (B.min'_le j (mem_filter.mpr ⟨jr,v,h,hv⟩))⟩

end Erdos64.ExpanderExactCycles
