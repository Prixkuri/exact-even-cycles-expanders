import Erdos64.ExpanderDegreeTraceFamilies
import Erdos64.ExpanderSampleRoutes

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles
open scoped Classical
open private routedAt_of_cover last_network_visit from Erdos64.ExpanderSampleRoutes

variable {V : Type*}

def tracePrefix (w : ℕ → V) (n : ℕ) : List V := List.ofFn (fun i : Fin (n+1) ↦ w i.val)

private theorem prefix_at (w : ℕ → V) (n i : ℕ) (hi : i ≤ n) :
    (tracePrefix w n)[i]? = some (w i) := by
  rw [List.getElem?_eq_getElem (by simpa [tracePrefix] using Nat.lt_succ_of_le hi)]
  simp only [tracePrefix,List.getElem_ofFn]

private theorem prefix_hit {w : ℕ → V} {n i : ℕ} {a : V}
    (h : (tracePrefix w n)[i]? = some a) : w i = a := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have hn : i ≤ n := by simpa [tracePrefix,Nat.lt_succ_iff] using hi
  exact Option.some.inj ((prefix_at w n i hn).symm.trans h)

private theorem prefix_mem {w : ℕ → V} {n : ℕ} {a : V} (h : a ∈ tracePrefix w n) :
    a ∈ Set.range w := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  exact ⟨i,prefix_hit hi⟩

private theorem traceFamily_cutoff {paths : List (ℕ → V)} (finite : paths.Pairwise FiniteMeet) :
    ∃ k : ℕ, paths.Pairwise (fun a b ↦ ∀ s t, a s = b t → s ≤ k ∧ t ≤ k) := by
  induction paths with
  | nil => exact ⟨0,by simp⟩
  | cons a rest ih =>
    obtain ⟨meet,pairs⟩ := List.pairwise_cons.mp finite
    obtain ⟨k,hk⟩ := ih pairs
    have cut (b : ℕ → V) (hb : b ∈ rest) :
        ∃ j : ℕ, ∀ s t, a s = b t → s ≤ j ∧ t ≤ j := by
      let S := (meet b hb).toFinset
      refine ⟨S.sup (fun p ↦ max p.1 p.2),fun s t eq ↦ ?_⟩
      have h : (s,t) ∈ S := by simpa [S] using eq
      have le := Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) h
      exact ⟨(le_max_left _ _).trans le,(le_max_right _ _).trans le⟩
    choose j hj using cut
    let K := max k (rest.attach.toFinset.sup (fun b ↦ j b b.property))
    refine ⟨K,List.pairwise_cons.mpr ⟨?_,?_⟩⟩
    · intro b hb s t eq
      have bound : j b hb ≤ K := (Finset.le_sup (s := rest.attach.toFinset)
        (f := fun b ↦ j b b.property) (by simp : (⟨b,hb⟩ : {x // x ∈ rest}) ∈ rest.attach.toFinset)).trans (le_max_right _ _)
      exact ⟨(hj b hb s t eq).1.trans bound,(hj b hb s t eq).2.trans bound⟩
    · exact hk.imp (fun h s t eq ↦ ⟨(h s t eq).1.trans (le_max_left _ _),(h s t eq).2.trans (le_max_left _ _)⟩)

theorem routed_trace_prefixes [DecidableEq V] (G : SimpleGraph V) {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (paths : List (ℕ → V))
    (finite : paths.Pairwise FiniteMeet)
    (valid : ∀ w ∈ paths, (w 0 = x ∨ w 0 = y) ∧ TransientTrace G (w 0) w ∧
      ∀ i, w (i+1) ∉ insert x (insert y B))
    (cover : ∀ a, ∃ w ∈ paths, a ∉ Set.range w) :
    ∃ k L : ℕ, k < L ∧
      paths.Pairwise (fun a b ↦ ∀ s t, a s = b t → s ≤ k ∧ t ≤ k) ∧
      (∀ w ∈ paths, ∀ t > L, w t ∉ (paths.map (tracePrefix · (k+1))).flatten) ∧
      ∀ n > k, RoutedExits G x y B k L (paths.map (tracePrefix · n)) := by
  obtain ⟨k,earlyPaths⟩ := traceFamily_cutoff finite
  let network := (paths.map (tracePrefix · (k+1))).flatten.toFinset
  have cutoff (w) (hw : w ∈ paths) := (valid w hw).2.1.2.2 network
  choose L hL using cutoff
  let limit := max (k+1) (paths.attach.toFinset.sup (fun w ↦ L w w.property))
  have exits (w) (hw : w ∈ paths) (t) (ht : limit < t) :
      w t ∉ (paths.map (tracePrefix · (k+1))).flatten := by
    have bound : L w hw ≤ limit := (Finset.le_sup (s := paths.attach.toFinset)
      (f := fun w ↦ L w w.property) (by simp : (⟨w,hw⟩ : {x // x ∈ paths}) ∈ paths.attach.toFinset)).trans (le_max_right _ _)
    simpa only [network,List.mem_toFinset] using hL w hw t (bound.trans_lt ht)
  refine ⟨k,limit,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),earlyPaths,exits,fun n hn ↦ ?_⟩
  let ss := paths.map (tracePrefix · n)
  have heads : ∀ xs ∈ ss, xs.head? = some x ∨ xs.head? = some y := by
    intro xs hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    simpa [List.head?_eq_getElem?,prefix_at w n 0 (Nat.zero_le _)] using (valid w hw).1
  have chains : ∀ xs ∈ ss, xs.IsChain (fun a b ↦ a = b ∨ G.Adj a b) := by
    intro xs hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rw [List.isChain_iff_getElem]
    intro i hi
    simpa only [tracePrefix,List.getElem_ofFn] using (valid w hw).2.1.2.1 i
  have safe : ∀ xs ∈ ss, ∀ z ∈ xs.tail, z ∉ insert x (insert y B) := by
    intro xs hx z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
    have hit : (tracePrefix w n)[i+1]? = some z := by
      simpa [List.getElem?_tail] using hi
    exact prefix_hit hit ▸ (valid w hw).2.2 i
  have off : ∀ z, ∃ xs ∈ ss, z ∉ xs := by
    intro z
    obtain ⟨w,hw,miss⟩ := cover z
    exact ⟨_,List.mem_map_of_mem hw,fun h ↦ miss (prefix_mem h)⟩
  have long : ∀ ws ∈ ss, k+1 < ws.length := by
    intro ws hw
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hw
    simpa [tracePrefix] using Nat.succ_lt_succ hn
  have early : ss.Pairwise (fun xs ys ↦ ¬ ∃ s t z, (k < s ∨ k < t) ∧
      xs[s]? = some z ∧ ys[t]? = some z) := by
    rw [List.pairwise_map]
    apply earlyPaths.imp
    rintro a b h ⟨s,t,z,late,ha,hb⟩
    obtain ⟨leS,leT⟩ := h s t ((prefix_hit ha).trans (prefix_hit hb).symm)
    exact late.elim (not_lt_of_ge leS) (not_lt_of_ge leT)
  have away : ∀ ws ∈ ss, ∀ t z, limit < t → ws[t]? = some z →
      z ∉ (ss.map (List.take (k+2))).flatten := by
    intro ws hw t z ht hit mem
    obtain ⟨w,hPath,rfl⟩ := List.mem_map.mp (show ws ∈ paths.map (tracePrefix · n) from hw)
    apply exits w hPath t ht
    rw [prefix_hit hit]
    obtain ⟨xs,hxs,hz⟩ := List.mem_flatten.mp mem
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hxs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hys
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hz
    have lt : j < k+2 := (List.getElem?_eq_some_iff.mp hj).1.trans_le (List.length_take_le ..)
    rw [List.getElem?_take_of_lt lt] at hj
    have jle : j ≤ k+1 := by omega
    exact List.mem_flatten.mpr
      ⟨_,List.mem_map_of_mem ha,List.mem_of_getElem? ((prefix_at a (k+1) j jle).trans
        (congrArg some (prefix_hit hj)))⟩
  choose cut hc using (fun ws : {ws // ws ∈ ss} ↦ last_network_visit ss k limit long early away ws ws.property)
  let c (ws : List V) := if hw : ws ∈ ss then cut ⟨ws,hw⟩ else 0
  change RoutedExits G x y B k limit ss
  refine ⟨c,routedAt_of_cover G shore c ss heads chains safe off,?_⟩
  intro ws hw
  have eq : c ws = cut ⟨ws,hw⟩ := dif_pos hw
  rw [eq]
  exact hc ⟨ws,hw⟩

open MeasureTheory in
/-- The two boundary vertices admit disjoint routes through finite sampled
prefixes, with last exits bounded independently of the truncation horizon. -/
theorem exists_two_shore_routed_exits [DecidableEq V] [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [Fact (∀ v, 0 < G.degree v)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (finite : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    ∃ paths : List (ℕ → V), ∃ k L : ℕ, k < L ∧
      ∀ n > k, RoutedExits G x y B k L (paths.map (tracePrefix · n)) := by
  obtain ⟨paths,pairs,valid,cover⟩ := exists_two_shore_trace_family G shore noShore transient finite escape
  obtain ⟨k,L,lt,_,_,routes⟩ := routed_trace_prefixes G shore paths pairs valid cover
  exact ⟨paths,k,L,lt,routes⟩

end Erdos64.ExpanderDegreeMoments
