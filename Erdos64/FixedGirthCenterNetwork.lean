import Erdos64.FixedGirthAttachedFamily

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph

/-- Fixed before choosing a graph, a label type or any geometric parameters. -/
noncomputable def centerCount := exists_aligned_alternating_lengths.choose + 2

/-- The two oriented ends always belong to the common carrier, even
when no switches are used. -/
theorem RingSegment.endpoints {V : Type*} {G : SimpleGraph V} (P : RingSegment G) :
    P.src ∈ P.core ∧ P.dst ∈ P.core := by
  obtain ⟨p,_,_,sub⟩ := P.routes [] (List.nil_sublist _)
  exact ⟨sub _ p.start_mem_support,sub _ p.end_mem_support⟩

/-- Apply the simultaneous Ramsey selection to a network of attached
chains. Ports are indexed by the neighbor toward which the chain runs.
Tree turns use the induced center metric, so their lengths are symmetric
before any paths in the selected octagon are chosen. -/
theorem power_cycle_of_center_network_at_bound {V J : Type*} [DecidableEq V] [Nonempty J]
    (G : SimpleGraph V) :
    ∀ (_ : Fin exists_aligned_alternating_lengths.choose ↪ J) (A : J → Finset V) (port : ∀ x, J → ↥(A x))
      (P : J → J → RingSegment G) (D threshold k : ℕ),
    2 ≤ k → 4*threshold = 2^k →
    (∀ x y, x ≠ y → (P x y).src = (port x y).val ∧ (P x y).dst = (port y x).val) →
    (∀ x y, (P x y).base = (P y x).base) →
    (∀ x y, x ≠ y → Disjoint (A x) (A y)) →
    (∀ x y z w, x ≠ y → z ≠ w → ¬ ((x=z ∧ y=w) ∨ (x=w ∧ y=z)) →
      Disjoint (P x y).core (P z w).core) →
    (∀ x y z a, x ≠ y → a ∈ (P x y).core → a ∈ A z →
      (x=z ∧ a=(P x y).src) ∨ (y=z ∧ a=(P x y).dst)) →
    (∀ x (u v : ↥(A x)), ∃ p : (G.induce (A x : Set V)).Walk u v, p.length ≤ D) →
    (∀ x y, x ≠ y → ∀ d ≤ D, 2*(d + (P x y).base) ≤ threshold ∧
      threshold ≤ 2*(d + (P x y).base + 4*(P x y).capacity)) → HasPowerCycle G := by
  classical
  let N := exists_aligned_alternating_lengths.choose
  have ramsey := exists_aligned_alternating_lengths.choose_spec
  intro label A port P D threshold k hk target ends symm centers chains contact diameter bracket
  let f (x : ℕ) := if h : x < N then label ⟨x,h⟩ else Classical.arbitrary J
  let turn (x y z : J) := (G.induce (A x : Set V)).dist (port x y) (port x z)
  obtain ⟨e,sub,aligned⟩ := ramsey (Finset.range N) (by simp [N])
    (fun x y => (P (f x) (f y)).base) (fun x y z => turn (f x) (f y) (f z))
    (fun x y => symm ..) (fun x y z => SimpleGraph.dist_comm ..)
  let a (i : Fin 8) := f (e (alternatingCenter i))
  have inject : Function.Injective a := by
    intro i j eq
    have lt (t) := Finset.mem_range.mp (sub (alternatingCenter t))
    simp only [a,f,dif_pos (lt _)] at eq
    have key := e.injective (congrArg Fin.val (label.injective eq))
    exact (by decide : Function.Injective alternatingCenter) key
  let E (i : Fin 8) := P (a i) (a (i+1))
  let u (i : Fin 8) := port (a i) (a (i-1))
  let v (i : Fin 8) := port (a i) (a (i+1))
  have ne (i : Fin 8) : a i ≠ a (i+1) :=
    fun h => (by decide : ∀ t : Fin 8, t ≠ t+1) i (inject h)
  have start (i) : (E i).src = (v i).val := (ends _ _ (ne i)).1
  have finish (i) : (E i).dst = (u (i+1)).val := by
    simpa [u] using (ends _ _ (ne i)).2
  have packed (i j) (h : i ≠ j) : Disjoint (E i).core (E j).core := by
    apply chains _ _ _ _ (ne i) (ne j)
    rintro (⟨eq,_⟩|⟨rev,back⟩)
    · exact h (inject eq)
    · exact (by decide : ∀ i j : Fin 8, i = j+1 → i+1 ≠ j) i j (inject rev) (inject back)
  have distinct (i) : u i ≠ v i := by
    intro eq
    have off := packed (i-1) i ((by decide : ∀ i : Fin 8, i-1 ≠ i) i)
    have tail := (E (i-1)).endpoints.2
    rw [finish,sub_add_cancel,eq,← start] at tail
    exact Finset.disjoint_left.mp off tail (E i).endpoints.1
  have path (i) := diameter (a i) (u i) (v i)
  refine power_cycle_of_attached_octagon (fun i => A (a i)) E u v distinct
    (fun i => ⟨(path i).choose⟩) start finish packed
    (fun i j h => centers _ _ (fun eq => h (inject eq))) ?_ threshold k hk target ?_ aligned
  · intro i j x hx ha
    rcases contact _ _ _ _ (ne i) hx ha with ⟨_,hit⟩|⟨eq,hit⟩
    · exact Or.inl hit
    · exact Or.inr ⟨inject eq,hit⟩
  · intro i
    exact bracket _ _ (ne i) _ ((SimpleGraph.dist_le (path i).choose).trans (path i).choose_spec)

def RingSegment.reverse {V : Type*} {G : SimpleGraph V} (P : RingSegment G) : RingSegment G where
  src := P.dst
  dst := P.src
  core := P.core
  base := P.base
  positive := P.positive
  steps := P.steps
  routes := P.routes.reverse

set_option maxHeartbeats 500000 in
/-- Only one attached chain for each unordered pair is needed. The
reverse orientation reuses its core, switches and baseline. -/
theorem power_cycle_of_unordered_center_network_at_bound {V J : Type*} [DecidableEq V] [LinearOrder J]
    [Nonempty J] (G : SimpleGraph V) :
    ∀ (_ : Fin centerCount ↪ J) (A : J → Finset V)
      (P : {p : J × J // p.1 < p.2} → RingSegment G) (D threshold k : ℕ),
    2 ≤ k → 4*threshold = 2^k →
    (∀ p, (P p).src ∈ A p.val.1 ∧ (P p).dst ∈ A p.val.2) →
    (∀ x y, x ≠ y → Disjoint (A x) (A y)) →
    (∀ p q, p ≠ q → Disjoint (P p).core (P q).core) →
    (∀ p z a, a ∈ (P p).core → a ∈ A z →
      (p.val.1=z ∧ a=(P p).src) ∨ (p.val.2=z ∧ a=(P p).dst)) →
    (∀ x (u v : ↥(A x)), ∃ path : (G.induce (A x : Set V)).Walk u v, path.length ≤ D) →
    (∀ p, ∀ d ≤ D, 2*(d+(P p).base) ≤ threshold ∧
      threshold ≤ 2*(d+(P p).base+4*(P p).capacity)) → HasPowerCycle G := by
  classical
  let n := exists_aligned_alternating_lengths.choose
  have network := power_cycle_of_center_network_at_bound (J := J) G
  change ∀ (_ : Fin (n+2) ↪ J) _, _
  intro label A P D threshold k hk target ends centers chains contact diameter bracket
  let first := label ⟨0,by omega⟩
  let second := label ⟨1,by omega⟩
  have diff : first ≠ second := fun h => by
    have eq := congrArg Fin.val (label.injective h)
    contradiction
  let key (x y : J) (ne : x ≠ y) : {p : J × J // p.1 < p.2} :=
    ⟨(min x y,max x y),by rcases lt_or_gt_of_ne ne with h|h <;> simpa [h.le] using h⟩
  let edge (x y : J) : RingSegment G := if ne : x = y then P (key first second diff)
    else if x < y then P (key x y ne) else (P (key x y ne)).reverse
  have start (x y : J) (ne : x ≠ y) : (edge x y).src ∈ A x := by
    rcases lt_or_gt_of_ne ne with h|h
    · simpa [edge,key,ne,h,h.le] using (ends (key x y ne)).1
    · simpa [edge,key,ne,not_lt.mpr h.le,h.le,RingSegment.reverse] using (ends (key x y ne)).2
  have non (x : J) : (A x).Nonempty := by
    by_cases h : x = first
    · exact ⟨_,start x second (h ▸ diff)⟩
    · exact ⟨_,start x first h⟩
  let port (x y : J) : ↥(A x) := if ne : x = y then ⟨_,(non x).choose_spec⟩
    else ⟨_,start x y ne⟩
  have swap (x y : J) (ne : x ≠ y) : key x y ne = key y x ne.symm := by
    apply Subtype.ext
    simp [key,min_comm,max_comm]
  have orient (x y : J) (ne : x ≠ y) : edge y x = (edge x y).reverse := by
    rw [show edge y x = _ from dif_neg ne.symm,show edge x y = _ from dif_neg ne,← swap x y ne]
    rcases lt_or_gt_of_ne ne with h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,not_lt.mpr h.le,RingSegment.reverse]
  have core (x y : J) (ne : x ≠ y) : (edge x y).core = (P (key x y ne)).core := by
    simp only [edge,dif_neg ne]; split <;> rfl
  let emb : Fin n ↪ J := (Fin.castLEEmb (by omega : n ≤ n+2)).trans label
  apply network emb A port edge D threshold k hk target
  · intro x y ne
    simp [port,ne,ne.symm,orient x y ne,RingSegment.reverse]
  · intro x y
    by_cases ne : x = y
    · rw [ne]
    · rw [orient x y ne]; rfl
  · exact centers
  · intro x y z w xy zw apart
    rw [core _ _ xy,core _ _ zw]
    apply chains
    intro eq
    have he := congrArg Subtype.val eq
    rcases lt_or_gt_of_ne xy with h|h <;> rcases lt_or_gt_of_ne zw with g|g <;>
      simp [key,h.le,g.le] at he <;> tauto
  · intro x y z a ne hit inside
    rw [core _ _ ne] at hit
    have hc := contact _ z a hit inside
    rcases lt_or_gt_of_ne ne with h|h
    · simpa [key,edge,ne,h,h.le] using hc
    · simpa [key,edge,ne,not_lt.mpr h.le,h.le,RingSegment.reverse] using hc.symm
  · exact diameter
  · intro x y ne d cap
    have bound := bracket (key x y ne) d cap
    simp only [edge,dif_neg ne]
    split <;> exact bound

theorem power_cycle_of_center_network {V J : Type*} [DecidableEq V] [Nonempty J]
    (G : SimpleGraph V) :
    ∃ N : ℕ, ∀ (_ : Fin N ↪ J) (A : J → Finset V) (port : ∀ x, J → ↥(A x))
      (P : J → J → RingSegment G) (D threshold k : ℕ),
    2 ≤ k → 4*threshold = 2^k →
    (∀ x y, x ≠ y → (P x y).src = (port x y).val ∧ (P x y).dst = (port y x).val) →
    (∀ x y, (P x y).base = (P y x).base) →
    (∀ x y, x ≠ y → Disjoint (A x) (A y)) →
    (∀ x y z w, x ≠ y → z ≠ w → ¬ ((x=z ∧ y=w) ∨ (x=w ∧ y=z)) →
      Disjoint (P x y).core (P z w).core) →
    (∀ x y z a, x ≠ y → a ∈ (P x y).core → a ∈ A z →
      (x=z ∧ a=(P x y).src) ∨ (y=z ∧ a=(P x y).dst)) →
    (∀ x (u v : ↥(A x)), ∃ p : (G.induce (A x : Set V)).Walk u v, p.length ≤ D) →
    (∀ x y, x ≠ y → ∀ d ≤ D, 2*(d + (P x y).base) ≤ threshold ∧
      threshold ≤ 2*(d + (P x y).base + 4*(P x y).capacity)) → HasPowerCycle G :=
  ⟨exists_aligned_alternating_lengths.choose, power_cycle_of_center_network_at_bound G⟩

theorem power_cycle_of_unordered_center_network {V J : Type*} [DecidableEq V] [LinearOrder J]
    [Nonempty J] (G : SimpleGraph V) :
    ∃ N : ℕ, ∀ (_ : Fin N ↪ J) (A : J → Finset V)
      (P : {p : J × J // p.1 < p.2} → RingSegment G) (D threshold k : ℕ),
    2 ≤ k → 4*threshold = 2^k →
    (∀ p, (P p).src ∈ A p.val.1 ∧ (P p).dst ∈ A p.val.2) →
    (∀ x y, x ≠ y → Disjoint (A x) (A y)) →
    (∀ p q, p ≠ q → Disjoint (P p).core (P q).core) →
    (∀ p z a, a ∈ (P p).core → a ∈ A z →
      (p.val.1=z ∧ a=(P p).src) ∨ (p.val.2=z ∧ a=(P p).dst)) →
    (∀ x (u v : ↥(A x)), ∃ path : (G.induce (A x : Set V)).Walk u v, path.length ≤ D) →
    (∀ p, ∀ d ≤ D, 2*(d+(P p).base) ≤ threshold ∧
      threshold ≤ 2*(d+(P p).base+4*(P p).capacity)) → HasPowerCycle G :=
  ⟨centerCount, power_cycle_of_unordered_center_network_at_bound G⟩

end Erdos64.FixedOrdinaryGirth
