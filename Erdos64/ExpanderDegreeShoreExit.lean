import Erdos64.ExpanderDegreeShoreLaw

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph MeasureTheory ExpanderExactCycles
open scoped Classical ENNReal
open private prefix_at prefix_hit from Erdos64.ExpanderDegreeTraceRoutes

variable {V : Type} {ι : Type}

structure ShoreExit (V ι : Type) where
  region : Finset V
  left : V
  right : V
  first : ι
  second : ι
  leftTime : ℕ
  rightTime : ℕ

instance [Countable V] [Countable ι] : Countable (ShoreExit V ι) :=
  Function.Injective.countable (f := fun c ↦
    (c.region,c.left,c.right,c.first,c.second,c.leftTime,c.rightTime)) (by
      intro a b h
      cases a
      cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
      rfl)

def ShoreExit.routes [DecidableEq V] (c : ShoreExit V ι) (G : SimpleGraph V)
    (B : Finset V) (x y : V) : Prop :=
  c.first ≠ c.second ∧ insert x (insert y B) ⊆ c.region ∧
    ∃ (p : G.Walk x c.left) (q : G.Walk y c.right),
      p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
      (∀ z, z ∈ p.support ∨ z ∈ q.support → z ∉ B) ∧
      (∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ c.region)

def ShoreExit.tailEvent (c : ShoreExit V ι) (z : ι → ℕ → V) : Prop :=
  z c.first c.leftTime = c.left ∧ z c.second c.rightTime = c.right ∧
  (∀ t > c.leftTime, z c.first t ∉ c.region) ∧
  (∀ t > c.rightTime, z c.second t ∉ c.region) ∧
  ∀ s t, c.leftTime ≤ s → c.rightTime ≤ t → z c.first s ≠ z c.second t

theorem shore_exit_of_routed_prefix [DecidableEq V]
    (G : SimpleGraph V) {B : Finset V} {x y : V} (labels : List ι) (z : ι → ℕ → V)
    (k L : ℕ)
    (route : RoutedExits G x y B k L ((labels.map z).map (tracePrefix · L)))
    (early : (labels.map z).Pairwise (fun a b ↦ ∀ s t, a s = b t → s ≤ k ∧ t ≤ k))
    (away : ∀ w ∈ labels.map z, ∀ t > L,
      w t ∉ ((labels.map z).map (tracePrefix · (k+1))).flatten)
    (safe : ∀ i t, z i (t+1) ∉ insert x (insert y B)) :
    ∃ c : ShoreExit V ι, c.routes G B x y ∧ c.tailEvent z := by
  classical
  let paths := labels.map z
  let ss := paths.map (tracePrefix · L)
  obtain ⟨cut,pathsAt,ends⟩ := route
  obtain ⟨xs,hxs,ys,hys,ne,u,v,tipX,tipY,p,q,hp,hq,sep,out,inside⟩ := pathsAt
  obtain ⟨_,m,hm,km,a,ma,hitX,offX⟩ := ends xs hxs
  obtain ⟨_,n,hn,kn,b,nb,hitY,offY⟩ := ends ys hys
  obtain rfl : a = u := Option.some.inj (ma.symm.trans tipX)
  obtain rfl : b = v := Option.some.inj (nb.symm.trans tipY)
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (show xs ∈ ss from hxs)
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (show ys ∈ ss from hys)
  obtain ⟨i,hi,fi⟩ := List.mem_map.mp (show f ∈ paths from hf)
  obtain ⟨j,hj,gj⟩ := List.mem_map.mp (show g ∈ paths from hg)
  have fg : f ≠ g := fun eq ↦ ne (congrArg (tracePrefix · L) eq)
  let T := insert x (insert y B) ∪ (ss.map (List.take (k+2))).flatten.toFinset
  let c : ShoreExit V ι := ⟨T,a,b,i,j,m,n⟩
  have includeNetwork : (ss.map (List.take (k+2))).flatten ⊆
      (paths.map (tracePrefix · (k+1))).flatten := by
    intro a ha
    obtain ⟨pr,hpr,h⟩ := List.mem_flatten.mp ha
    obtain ⟨ws,hws,rfl⟩ := List.mem_map.mp hpr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (show ws ∈ ss from hws)
    obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp h
    have small : r < k+2 := (List.getElem?_eq_some_iff.mp hr).1.trans_le (List.length_take_le ..)
    rw [List.getElem?_take_of_lt small] at hr
    have hit := (prefix_at w (k+1) r (by omega)).trans (congrArg some (prefix_hit hr))
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hw,List.mem_of_getElem? hit⟩
  let incl : sampleGraph G (ss.map (fun ws ↦ ws.take (cut ws+1))) ≤ G := inf_le_left
  let hom := SimpleGraph.Hom.ofLE incl
  have same {r s} (w : (sampleGraph G (ss.map (fun ws ↦ ws.take (cut ws+1)))).Walk r s) :
      (w.map hom).support = w.support := by simp [Walk.support_map,hom,SimpleGraph.Hom.ofLE]
  have different : i ≠ j := fun eq ↦ fg (fi.symm.trans (eq ▸ gj))
  refine ⟨c,⟨different,Finset.subset_union_left, p.map hom,q.map hom,
    Walk.map_isPath_of_injective (f := hom) (fun _ _ h ↦ h) hp,
    Walk.map_isPath_of_injective (f := hom) (fun _ _ h ↦ h) hq,
    by simpa only [same] using sep,by simpa only [same] using out,?_⟩,?_⟩
  · intro a ha
    rcases inside a (by simpa only [same] using ha) with rfl | rfl | mem
    · simp [c,T]
    · simp [c,T]
    · apply Finset.mem_union_right
      apply List.mem_toFinset.mpr
      obtain ⟨pr,hpr,mem⟩ := List.mem_flatten.mp mem
      obtain ⟨ws,hws,rfl⟩ := List.mem_map.mp hpr
      refine List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hws,?_⟩
      obtain ⟨r,hit⟩ := List.mem_iff_getElem?.mp mem
      have le := (ends ws hws).1
      have small := (List.getElem?_eq_some_iff.mp hit).1.trans_le (List.length_take_le ..)
      rw [List.getElem?_take_of_lt small] at hit
      exact List.mem_of_getElem? ((List.getElem?_take_of_lt (show r < k+2 by omega)).trans hit)
  · have noLater (w : ℕ → V) (hw : w ∈ paths) (r : ℕ)
        (safe : ∀ a > r, w a ∉ insert x (insert y B))
        (off : ∀ t a, r < t → (tracePrefix w L)[t]? = some a → a ∉ (ss.map (List.take (k+2))).flatten) :
        ∀ t > r, w t ∉ T := by
      intro t ht mem
      rcases Finset.mem_union.mp mem with old | net
      · exact safe t ht old
      · have hit := List.mem_toFinset.mp net
        by_cases h : t ≤ L
        · exact off t _ ht (prefix_at w L t h) hit
        · exact away w hw t (lt_of_not_ge h) (includeNetwork hit)
    have safeAt (i : ι) (r t : ℕ) (ht : r < t) : z i t ∉ insert x (insert y B) := by
      cases t with
      | zero => omega
      | succ t => exact safe i t
    have nx := noLater f hf m (fi ▸ safeAt i m) offX
    have ny := noLater g hg n (gj ▸ safeAt j n) offY
    refine ⟨fi.symm ▸ prefix_hit hitX,gj.symm ▸ prefix_hit hitY,fi.symm ▸ nx,gj.symm ▸ ny,?_⟩
    intro s t hs ht eq
    have symm : Symmetric (fun f g : ℕ → V ↦ ∀ s t, f s = g t → s ≤ k ∧ t ≤ k) :=
      fun _ _ h s t e ↦ (h t s e.symm).symm
    have bound := early.forall symm hf hg fg s t (by simpa [← fi,← gj] using eq)
    exact (km.trans_le hs).not_ge bound.1

theorem shore_exit_of_trace_family [Fintype ι] [DecidableEq V]
    (G : SimpleGraph V) {B : Finset V} {x y : V} (shore : IsTwoVertexShore G B x y)
    (z : ι → ℕ → V)
    (valid : ∀ i, (z i 0 = x ∨ z i 0 = y) ∧ TransientTrace G (z i 0) (z i) ∧
      ∀ t, z i (t+1) ∉ insert x (insert y B))
    (finite : ∀ i j, i ≠ j → FiniteMeet (z i) (z j))
    (cover : ∀ a, ∃ i, a ∉ Set.range (z i)) :
    ∃ c : ShoreExit V ι, c.routes G B x y ∧ c.tailEvent z := by
  classical
  let labels := (Finset.univ : Finset ι).toList
  let paths := labels.map z
  have pairs : paths.Pairwise FiniteMeet := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList _).imp (fun h ↦ finite _ _ h)
  obtain ⟨k,L,hkl,early,away,route⟩ := routed_trace_prefixes G shore paths pairs
    (fun w hw ↦ by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw; exact valid i)
    (fun a ↦ by obtain ⟨i,hi⟩ := cover a; exact ⟨_,List.mem_map_of_mem (by simp [labels]),hi⟩)
  exact shore_exit_of_routed_prefix G labels z k L (route L hkl) early away (fun i ↦ (valid i).2.2)
/-- A countable set of possible deterministic routes suffices to select one
joint tail event with positive probability. -/
theorem positive_fixed_shore_exit [Countable V] [Countable ι] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (x y : V) [MeasurableSpace (ι → ℕ → V)]
    (μ : Measure (ι → ℕ → V)) {E : Set (ι → ℕ → V)} (positive : 0 < μ E)
    (route : ∀ᵐ z ∂μ, z ∈ E → ∃ c : ShoreExit V ι, c.routes G A x y ∧ c.tailEvent z) :
    ∃ c : ShoreExit V ι, c.routes G A x y ∧ 0 < μ {z | c.tailEvent z} := by
  let S (c : ShoreExit V ι) : Set (ι → ℕ → V) := {z | c.routes G A x y ∧ c.tailEvent z}
  have covered : ∀ᵐ z ∂μ, z ∈ E → z ∈ ⋃ c, S c := by
    filter_upwards [route] with z hz he
    obtain ⟨c,hc,ht⟩ := hz he
    exact Set.mem_iUnion.mpr ⟨c,hc,ht⟩
  by_contra none
  have null (c : ShoreExit V ι) : μ (S c) = 0 := by
    by_cases h : c.routes G A x y
    · have eq : S c = {z | c.tailEvent z} := by ext z; simp [S,h]
      rw [eq]
      exact le_antisymm (le_of_not_gt (fun pos ↦ none ⟨c,h,pos⟩)) bot_le
    · have eq : S c = ∅ := by ext z; simp [S,h]
      rw [eq,measure_empty]
  exact positive.not_ge (measure_iUnion_null null ▸ measure_mono_ae covered)

/-- The positive shore-family event yields a fixed pair of labeled exits,
fixed exit times, and a fixed protected region. -/
theorem exists_positive_shore_exit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [DecidableEq V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [Fact (∀ v, 0 < G.degree v)] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    ∃ (ι : Type) (_ : Fintype ι) (root : ι → V) (c : ShoreExit V ι),
      c.routes G B x y ∧
      0 < halfFamilyMeasure G root {z | c.tailEvent z} := by
  obtain ⟨ι,inst,root,roots,positive⟩ := exists_positive_two_shore_family G shore noShore transient meeting escape
  letI := inst
  obtain ⟨c,routed,pos⟩ := positive_fixed_shore_exit G _ x y _ positive (by
    filter_upwards [halfFamily_ae_legal G root transient meeting] with z law hz
    refine shore_exit_of_trace_family G shore z (fun i ↦ ?_) law.2 hz.2
    exact ⟨(law.1 i).1.symm ▸ roots i,(law.1 i).1.symm ▸ law.1 i,hz.1 i⟩)
  exact ⟨ι,inst,root,c,routed,pos⟩

end Erdos64.ExpanderDegreeMoments

