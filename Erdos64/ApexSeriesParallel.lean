import Erdos64.BipartiteProjection
import Mathlib.Combinatorics.SimpleGraph.Copy

/-! Finite series and parallel steps for the four/eight-cycle classification. -/

namespace Erdos64.ApexSeriesParallel

open SimpleGraph

/-- Terminals are 0 and 1. Internal vertices are 2 through `internal + 1`. -/
structure Network where
  internal : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq

def Network.vertices (G : Network) : List Nat := List.range (G.internal + 2)

def Network.relabelEdges (G : Network) (f : Nat → Nat) : List (Nat × Nat) :=
  G.edges.map fun (u, v) => (f u, f v)

def edge : Network := ⟨0, [(0, 1)]⟩

def series (A B : Network) : Network :=
  let joint := A.internal + 2
  ⟨A.internal + B.internal + 1,
    A.relabelEdges (fun v => if v = 1 then joint else v) ++
    B.relabelEdges (fun v => if v = 0 then joint else if v = 1 then 1 else v + A.internal + 1)⟩

def parallel (A B : Network) : Network :=
  ⟨A.internal + B.internal,
    A.edges ++ B.relabelEdges (fun v => if v < 2 then v else v + A.internal)⟩

def triangle : Network := parallel edge (series edge edge)

def diamond : Network := parallel (series edge edge) (series edge (series triangle edge))

inductive Letter where
  | e | t | d
  deriving DecidableEq

def Letter.network : Letter → Network
  | .e => edge
  | .t => triangle
  | .d => diamond

def wordNetwork (a : Letter) : List Letter → Network
  | [] => a.network
  | b :: w => series a.network (wordNetwork b w)

inductive Word where
  | e | ee | eee
  | t | et | te | ete
  | tet | etet | tete | etete
  | d | ed | de | ede
  deriving DecidableEq

def Word.all : List Word :=
  [.e, .ee, .eee, .t, .et, .te, .ete, .tet, .etet, .tete, .etete, .d, .ed, .de, .ede]

theorem Word.mem_all (w : Word) : w ∈ Word.all := by cases w <;> decide

def Word.letters : Word → Letter × List Letter
  | .e => (.e, [])
  | .ee => (.e, [.e])
  | .eee => (.e, [.e, .e])
  | .t => (.t, [])
  | .et => (.e, [.t])
  | .te => (.t, [.e])
  | .ete => (.e, [.t, .e])
  | .tet => (.t, [.e, .t])
  | .etet => (.e, [.t, .e, .t])
  | .tete => (.t, [.e, .t, .e])
  | .etete => (.e, [.t, .e, .t, .e])
  | .d => (.d, [])
  | .ed => (.e, [.d])
  | .de => (.d, [.e])
  | .ede => (.e, [.d, .e])

def Word.network (w : Word) : Network := wordNetwork w.letters.1 w.letters.2

def Network.neighbors (G : Network) (v : Nat) : List Nat :=
  G.edges.filterMap fun (a, b) => if a = v then some b else if b = v then some a else none

def Network.graph (G : Network) : SimpleGraph Nat where
  Adj u v := u ≠ v ∧ ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges)
  symm := fun _ _ ⟨h, he⟩ => ⟨h.symm, he.symm⟩
  loopless := fun _ h => h.1 rfl

theorem Network.adj_of_mem_neighbors (G : Network) {u v : Nat}
    (h : v ∈ G.neighbors u) (hne : u ≠ v) : G.graph.Adj u v := by
  obtain ⟨⟨a, b⟩, hab, h⟩ := List.mem_filterMap.mp h
  change (if a = u then some b else if b = u then some a else none) = some v at h
  refine ⟨hne, ?_⟩
  split at h
  · rename_i ha
    exact Or.inl (by simpa [ha, Option.some.inj h] using hab)
  · split at h
    · rename_i hb
      exact Or.inr (by simpa [hb, Option.some.inj h] using hab)
    · cases h

def Network.marked (G : Network) (v : Nat) : Bool :=
  2 ≤ v && (G.neighbors v).length == 2

/-- Extend a path by new vertices, then test its last vertex. -/
def Network.search (G : Network) (accept : Nat → Bool) (n : Nat)
    (v : Nat) (seen : List Nat) : Bool :=
  match n with
  | 0 => accept v
  | n + 1 => (G.neighbors v).any fun u =>
      !seen.contains u && G.search accept n u (u :: seen)

def Network.hasCycle (G : Network) (n : Nat) : Bool :=
  G.vertices.any fun v => G.search (fun u => (G.neighbors u).contains v) (n - 1) v [v]

def Network.hasMarkedPath (G : Network) (n : Nat) : Bool :=
  G.vertices.any fun v => G.marked v && G.search G.marked n v [v]

def Network.bad (G : Network) : Bool :=
  G.hasCycle 4 || G.hasCycle 8 || G.hasMarkedPath 2 || G.hasMarkedPath 6

theorem Network.search_sound (G : Network) (accept : Nat → Bool) {n v : Nat}
    {seen : List Nat} (hv : v ∈ seen) (h : G.search accept n v seen) :
    ∃ u, ∃ p : G.graph.Walk v u, p.IsPath ∧ p.length = n ∧ accept u ∧
      ∀ z ∈ p.support.tail, z ∉ seen := by
  induction n generalizing v seen with
  | zero => exact ⟨v, .nil, Walk.IsPath.nil, rfl, h, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hstep⟩ := List.any_eq_true.mp h
    obtain ⟨hyfresh, hysearch⟩ := Bool.and_eq_true_iff.mp hstep
    have hynew : y ∉ seen := by simpa using hyfresh
    have hvy : v ≠ y := fun he => hynew (he ▸ hv)
    obtain ⟨u, p, hp, hl, hu, ht⟩ := ih (List.mem_cons_self ..) hysearch
    refine ⟨u, .cons (G.adj_of_mem_neighbors hy hvy) p, ?_, by simp [hl], hu, ?_⟩
    · apply hp.cons
      rw [p.support_eq_cons, List.mem_cons]
      exact fun hh => hh.elim hvy (fun hh => ht v hh (List.mem_cons_of_mem _ hv))
    · intro z hz
      change z ∈ p.support at hz
      rw [p.support_eq_cons, List.mem_cons] at hz
      exact hz.elim (fun he => he.symm ▸ hynew)
        (fun hz' hzseen => ht z hz' (List.mem_cons_of_mem _ hzseen))

theorem Network.hasCycle_sound (G : Network) {n : Nat} (hn : 3 ≤ n) (h : G.hasCycle n) :
    HasCycleLength G.graph n := by
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp h
  obtain ⟨u, p, hp, hl, hu, hseen⟩ := G.search_sound _ (List.mem_cons_self ..) hv
  have hne : v ≠ u := by
    have hnonempty : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    exact fun he => hseen u (p.end_mem_tail_support hnonempty) (by simp [he])
  have hclose := (G.adj_of_mem_neighbors (List.contains_iff.mp hu) hne.symm).symm
  let c : G.graph.Walk v v := .cons hclose p.reverse
  have hcl : c.length = n := by simp [c, hl]; omega
  rw [← hcl]
  exact ShortCycleReductions.cycleLength_of_nodup_tail c
    (by simpa [c] using hp.reverse.support_nodup) (hcl ▸ hn)

theorem Network.hasMarkedPath_sound (G : Network) {n : Nat} (hn : 0 < n)
    (h : G.hasMarkedPath n) :
    ∃ v u, v ≠ u ∧ G.marked v ∧ G.marked u ∧
      ∃ p : G.graph.Walk v u, p.IsPath ∧ p.length = n := by
  obtain ⟨v, _, hstep⟩ := List.any_eq_true.mp h
  obtain ⟨hm, hv⟩ := Bool.and_eq_true_iff.mp hstep
  obtain ⟨u, p, hp, hl, hu, hseen⟩ := G.search_sound _ (List.mem_cons_self ..) hv
  refine ⟨v, u, ?_, hm, hu, p, hp, hl⟩
  have hnonempty : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  exact fun he => hseen u (p.end_mem_tail_support hnonempty) (by simp [he])

def Network.Forbidden (G : Network) : Prop :=
  (∃ n, (n = 4 ∨ n = 8) ∧ HasCycleLength G.graph n) ∨
  ∃ n, (n = 2 ∨ n = 6) ∧ ∃ v u, v ≠ u ∧ G.marked v ∧ G.marked u ∧
    ∃ p : G.graph.Walk v u, p.IsPath ∧ p.length = n

theorem Network.bad_sound (G : Network) (h : G.bad) : G.Forbidden := by
  simp only [Network.bad, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl ⟨4, Or.inl rfl, G.hasCycle_sound (by decide) h⟩
  · exact Or.inl ⟨8, Or.inr rfl, G.hasCycle_sound (by decide) h⟩
  · exact Or.inr ⟨2, Or.inl rfl, G.hasMarkedPath_sound (by decide) h⟩
  · exact Or.inr ⟨6, Or.inr rfl, G.hasMarkedPath_sound (by decide) h⟩

def Network.direct (G : Network) : Bool := (G.neighbors 0).contains 1

def isCanonical (G : Network) : Bool :=
  Word.all.any (fun w => decide (G = w.network))

def parallelShape (a b : Word) : Bool :=
  (a == .e && b == .ee) || (a == .ee && b == .e) ||
  (a == .ee && b == .ete) || (a == .ete && b == .ee)

set_option maxHeartbeats 4000000 in
/-- Every ordered series pair is canonical or has one of the forbidden witnesses. -/
theorem series_check :
    ∀ a b : Word, isCanonical (series a.network b.network) ||
      (series a.network b.network).bad := by
  intro a b
  cases a <;> cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
/-- Every ordered parallel pair has duplicate terminals edges, agrees with one of the two
parallel shapes, or has a forbidden witness. Both orders are checked. -/
theorem parallel_check :
    ∀ a b : Word, (a.network.direct && b.network.direct) ||
      parallelShape a b || (parallel a.network b.network).bad := by
  intro a b
  cases a <;> cases b <;> decide +kernel

/-- Only an edge and a triangle have an edge between the terminals. -/
theorem direct_check :
    ∀ w : Word, w.network.direct → w = .e ∨ w = .t := by
  intro w
  cases w <;> decide +kernel

theorem series_classification (a b : Word)
    (h : ¬ (series a.network b.network).Forbidden) :
    ∃ w : Word, series a.network b.network = w.network := by
  have hgood := (Bool.or_eq_true_iff.mp (series_check a b)).resolve_right
    (fun hb => h (Network.bad_sound _ hb))
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hgood
  exact ⟨w, of_decide_eq_true hw⟩

theorem parallel_classification (a b : Word)
    (hd : ¬ (a.network.direct ∧ b.network.direct))
    (h : ¬ (parallel a.network b.network).Forbidden) :
    (a = .e ∧ b = .ee) ∨ (a = .ee ∧ b = .e) ∨
      (a = .ee ∧ b = .ete) ∨ (a = .ete ∧ b = .ee) := by
  have hgood := (Bool.or_eq_true_iff.mp (parallel_check a b)).resolve_right
    (fun hb => h (Network.bad_sound _ hb))
  have hs := (Bool.or_eq_true_iff.mp hgood).resolve_left
    (fun hb => hd (Bool.and_eq_true_iff.mp hb))
  simpa [parallelShape, or_assoc] using hs

section GraphTransfer

variable {V : Type*} {H : SimpleGraph V}

/-- A simple path disjoint from the apex closes with its two incident apex edges. -/
theorem cycle_of_apex_path {x u v : V} (p : H.Walk u v) (hp : p.IsPath)
    (hx : x ∉ p.support) (hu : H.Adj x u) (hv : H.Adj x v) (hn : 1 ≤ p.length) :
    HasCycleLength H (p.length + 2) := by
  let c := Walk.cons hu (p.concat hv.symm)
  have htail : c.support.tail.Nodup := by
    change (p.concat hv.symm).support.Nodup
    exact ((Walk.concat_isPath_iff hv.symm).mpr ⟨hp, hx⟩).support_nodup
  have hlen : c.length = p.length + 2 := by simp [c, Nat.add_assoc]
  rw [← hlen]
  exact ShortCycleReductions.cycleLength_of_nodup_tail c htail (by omega)

/-- The used labels of a network. Unused natural numbers are isolated. -/
def Network.carrier (N : Network) : Set Nat := {v | v < N.internal + 2}

def Network.Bounded (N : Network) : Prop :=
  ∀ e ∈ N.edges, e.1 ∈ N.carrier ∧ e.2 ∈ N.carrier

theorem Network.adj_mem_carrier {N : Network} (hN : N.Bounded) {a b : Nat}
    (h : N.graph.Adj a b) : a ∈ N.carrier ∧ b ∈ N.carrier := by
  rcases h.2 with he | he
  · exact hN (a, b) he
  · exact (hN (b, a) he).symm

private theorem walk_support_mem_carrier {N : Network} (hN : N.Bounded) {u v : Nat}
    (p : N.graph.Walk u v) (hu : u ∈ N.carrier) : ∀ t ∈ p.support, t ∈ N.carrier := by
  induction p with
  | nil => simpa using hu
  | cons e q ih =>
    simpa only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] using
      (And.intro hu (ih (N.adj_mem_carrier hN e).2))

private theorem walkOn {S : Set Nat} {J : SimpleGraph Nat} {u v : Nat}
    (p : J.Walk u v) (h : ∀ w ∈ p.support, w ∈ S) :
    ∃ q : (J.induce S).Walk ⟨u, h u p.start_mem_support⟩ ⟨v, h v p.end_mem_support⟩,
      q.map (SimpleGraph.Embedding.induce S).toHom = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons e q ih =>
    obtain ⟨p, hp⟩ := ih (fun w hw => h w (by simp [hw]))
    exact ⟨.cons (by exact e) p, by rw [Walk.map_cons, hp]⟩

private theorem marked_mem_carrier {N : Network} (hN : N.Bounded) {u : Nat}
    (hu : N.marked u) : u ∈ N.carrier := by
  have hlen := (Bool.and_eq_true_iff.mp hu).2
  have hnonempty : N.neighbors u ≠ [] := by
    intro he
    simp [he] at hlen
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hnonempty
  obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_filterMap.mp hv
  change (if a = u then some b else if b = u then some a else none) = some v at he
  split at he
  · rename_i ha
    exact ha ▸ (hN (a,b) hab).1
  · split at he
    · rename_i hb
      exact hb ▸ (hN (a,b) hab).2
    · cases he

/-- The finite certificates give a four- or eight-cycle in an actual graph when the
encoded network embeds away from the apex and each of its marked labels meets the apex. -/
theorem Network.forbidden_gives_apex_cycle {N : Network} (hN : N.Bounded)
    (f : (N.graph.induce N.carrier).Copy H) {x : V} (hx : x ∉ Set.range f)
    (hm : ∀ u : N.carrier, N.marked u → H.Adj x (f u)) (h : N.Forbidden) :
    HasCycleLength H 4 ∨ HasCycleLength H 8 := by
  rcases h with ⟨n, hn, u, p, hp, hl⟩ | ⟨n, hn, u, v, _, hu, hv, p, hp, hl⟩
  · have hstart : u ∈ N.carrier := by
      cases p with
      | nil => simp at hp
      | cons e q => exact (N.adj_mem_carrier hN e).1
    obtain ⟨q, hq⟩ := walkOn p (walk_support_mem_carrier hN p hstart)
    have hqc : q.IsCycle := (Walk.map_isCycle_iff_of_injective Subtype.val_injective).mp
      (hq.symm ▸ hp)
    have hql : q.length = n := by
      rw [← Walk.length_map (SimpleGraph.Embedding.induce _).toHom q, hq, hl]
    have hc : HasCycleLength H n :=
      ⟨_, q.map f.toHom, hqc.map f.injective, by simpa using hql⟩
    exact hn.elim (fun he => Or.inl (he ▸ hc)) (fun he => Or.inr (he ▸ hc))
  · obtain ⟨q, hq⟩ := walkOn p (walk_support_mem_carrier hN p (marked_mem_carrier hN hu))
    have hqp : q.IsPath := Walk.IsPath.of_map (hq.symm ▸ hp)
    have hql : q.length = n := by
      rw [← Walk.length_map (SimpleGraph.Embedding.induce _).toHom q, hq, hl]
    have havoid : x ∉ (q.map f.toHom).support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨w, _, hw⟩
      exact hx ⟨w, hw⟩
    have hlen : (q.map f.toHom).length + 2 = n + 2 := by simp [hql]
    have hc := cycle_of_apex_path (q.map f.toHom) (Walk.map_isPath_of_injective f.injective hqp)
      havoid (hm _ hu) (hm _ hv) (by simpa [hql] using (show 1 ≤ n by omega))
    rw [hlen] at hc
    rcases hn with rfl | rfl
    · exact Or.inl hc
    · exact Or.inr hc

/-- A copy of an encoded network in an apex-deleted graph whose internal
degree-two labels used by the certificate map to apex neighbors. -/
def Network.Realized (N : Network) (H : SimpleGraph V) (x : V) : Prop :=
  N.Bounded ∧ ∃ f : (N.graph.induce N.carrier).Copy H, x ∉ Set.range f ∧
    ∀ u : N.carrier, N.marked u → H.Adj x (f u)

theorem Network.Realized.not_forbidden {N : Network} {x : V}
    (hr : N.Realized H x) (h4 : ¬ HasCycleLength H 4) (h8 : ¬ HasCycleLength H 8) :
    ¬ N.Forbidden := by
  obtain ⟨hb, f, hx, hm⟩ := hr
  exact fun hf => (Network.forbidden_gives_apex_cycle hb f hx hm hf).elim h4 h8

end GraphTransfer

/-- A series-parallel construction with label-independent presentations for
its intermediate graphs. Parallel presentations permit either branch order. -/
inductive Decomposition {I : Type*} (Rep : I → Network → Prop) : I → Prop
  | edge {i} : Rep i edge → Decomposition Rep i
  | series {i j k} : Decomposition Rep i → Decomposition Rep j →
      (∀ A B, Rep i A → Rep j B → Rep k (series A B)) → Decomposition Rep k
  | parallel {i j k} : Decomposition Rep i → Decomposition Rep j →
      (∀ A B, Rep i A → Rep j B → ¬ (A.direct ∧ B.direct) ∧
        Rep k (parallel A B) ∧ Rep k (parallel B A)) → Decomposition Rep k

/-- Induction over all finite series-parallel constructions. -/
theorem Decomposition.classify {I : Type*} {Rep : I → Network → Prop} {i : I}
    (hd : Decomposition Rep i) (hgood : ∀ i N, Rep i N → ¬ N.Forbidden) :
    ∃ w : Word, Rep i w.network := by
  induction hd with
  | edge hr => exact ⟨.e, hr⟩
  | @series i j k _ _ hglue ihl ihr =>
    obtain ⟨a, ha⟩ := ihl
    obtain ⟨b, hb⟩ := ihr
    have h := hglue _ _ ha hb
    obtain ⟨w, hw⟩ := series_classification a b (hgood k _ h)
    exact ⟨w, hw ▸ h⟩
  | @parallel i j k _ _ hglue ihl ihr =>
    obtain ⟨a, ha⟩ := ihl
    obtain ⟨b, hb⟩ := ihr
    obtain ⟨hdis, hab, hba⟩ := hglue _ _ ha hb
    rcases parallel_classification a b hdis (hgood k _ hab) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.t, hab⟩
    · exact ⟨.t, hba⟩
    · exact ⟨.d, hab⟩
    · exact ⟨.d, hba⟩

theorem Decomposition.classify_away_from_apex {V I : Type*} {H : SimpleGraph V} {x : V}
    {Rep : I → Network → Prop} {i : I} (hd : Decomposition Rep i)
    (hreal : ∀ i N, Rep i N → N.Realized H x)
    (h4 : ¬ HasCycleLength H 4) (h8 : ¬ HasCycleLength H 8) :
    ∃ w : Word, Rep i w.network :=
  hd.classify (fun i N hr => (hreal i N hr).not_forbidden h4 h8)

private theorem four_of_triangle {V : Type*} {H : SimpleGraph V} {x : V}
    (f : (triangle.graph.induce triangle.carrier).Copy H) (hx : x ∉ Set.range f)
    (hmarked : ∀ v w : triangle.carrier, v ≠ w → H.Adj x (f v) ∨ H.Adj x (f w)) :
    HasCycleLength H 4 := by
  classical
  let a : triangle.carrier := ⟨0, by change 0 < 3; decide⟩
  let b : triangle.carrier := ⟨1, by change 1 < 3; decide⟩
  let c : triangle.carrier := ⟨2, by change 2 < 3; decide⟩
  have hab : a ≠ b := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Subtype.val h)
  have hac : a ≠ c := fun h => (by decide : (0 : Nat) ≠ 2) (congrArg Subtype.val h)
  have hbc : b ≠ c := fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Subtype.val h)
  have ab : H.Adj (f a) (f b) := f.toHom.map_adj (show triangle.graph.Adj 0 1 from ⟨by decide, by decide⟩)
  have ac : H.Adj (f a) (f c) := f.toHom.map_adj (show triangle.graph.Adj 0 2 from ⟨by decide, by decide⟩)
  have bc : H.Adj (f b) (f c) := f.toHom.map_adj (show triangle.graph.Adj 1 2 from ⟨by decide, by decide⟩)
  have close {u v w : triangle.carrier} (e : H.Adj (f u) (f v))
      (e' : H.Adj (f v) (f w)) (hn : u ≠ w) (hu : H.Adj x (f u)) (hw : H.Adj x (f w)) :
      HasCycleLength H 4 := by
    let p := Walk.cons e (Walk.cons e' .nil)
    have hp : p.IsPath := by
      change (Walk.cons e (Walk.cons e' .nil)).IsPath
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simpa using e'.ne⟩,
        by simpa using And.intro e.ne (fun he => hn (f.injective he))⟩
    have havoid : x ∉ p.support := by
      intro h
      apply hx
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact ⟨u, h.symm⟩
      · exact ⟨v, h.symm⟩
      · exact ⟨w, h.symm⟩
    exact cycle_of_apex_path p hp havoid hu hw (by change 1 ≤ (2 : Nat); decide)
  by_cases ha : H.Adj x (f a)
  · rcases hmarked b c hbc with hb | hc
    · exact close ac bc.symm hab ha hb
    · exact close ab bc hac ha hc
  · exact close ab.symm ac hbc ((hmarked a b hab).resolve_left ha)
      ((hmarked a c hac).resolve_left ha)

/-- Close the apex argument once a nontrivial rooted leaf-block decomposition is supplied.
The terminal edge survives in every presentation. If the root is a triangle, at most
one of its vertices may miss the apex. -/
theorem Decomposition.apex_cycle_of_root {V I : Type*} {H : SimpleGraph V} {x : V}
    {Rep : I → Network → Prop} {i : I} (hd : Decomposition Rep i)
    (hreal : ∀ i N, Rep i N → N.Realized H x)
    (hroot : ∀ N, Rep i N → N.direct ∧ 0 < N.internal)
    (htriangle : Rep i triangle →
      ∃ f : (triangle.graph.induce triangle.carrier).Copy H, x ∉ Set.range f ∧
        ∀ v w : triangle.carrier, v ≠ w → H.Adj x (f v) ∨ H.Adj x (f w)) :
    HasCycleLength H 4 ∨ HasCycleLength H 8 := by
  classical
  by_contra hn
  obtain ⟨w, hw⟩ := hd.classify_away_from_apex hreal
    (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
  obtain ⟨hdir, hsize⟩ := hroot _ hw
  rcases direct_check w hdir with rfl | rfl
  · exact (Nat.lt_irrefl 0 hsize)
  · obtain ⟨f, hf, hm⟩ := htriangle hw
    exact hn (Or.inl (four_of_triangle f hf hm))

end Erdos64.ApexSeriesParallel
