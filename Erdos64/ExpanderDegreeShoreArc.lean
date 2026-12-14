import Erdos64.ExpanderDegreePortProbability
import Erdos64.RootNeighborhood

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles MeasureTheory
open scoped Classical

variable {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

omit [∀ v, Fintype (G.neighborSet v)] in
private theorem shore_append_path [DecidableEq V] {B : Finset V} {x y u v : V}
    (l : G.Walk x u) (r : G.Walk y v) (p : G.Walk x y)
    (hl : l.IsPath) (hr : r.IsPath) (hp : p.IsPath)
    (sep : Disjoint l.support.toFinset r.support.toFinset)
    (out : ∀ z, z ∈ l.support ∨ z ∈ r.support → z ∉ B)
    (inside : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ B) :
    ((l.reverse.append p).append r).IsPath := by
  have noStart {a b : V} {w : G.Walk a b} (h : w.IsPath) : a ∉ w.support.tail := by
    have h := h.support_nodup
    rw [w.support_eq_cons] at h
    exact (List.nodup_cons.mp h).1
  have dis := Finset.disjoint_left.mp sep
  have left : l.reverse.support.Disjoint p.support.tail := by
    intro a ha hb
    rw [Walk.support_reverse,List.mem_reverse] at ha
    have nx : a ≠ x := fun eq ↦ noStart hp (eq ▸ hb)
    have ny : a ≠ y := fun eq ↦ dis (List.mem_toFinset.mpr ha)
      (List.mem_toFinset.mpr (eq ▸ r.start_mem_support))
    exact out a (Or.inl ha) (inside a (List.mem_of_mem_tail hb) nx ny)
  have right : (l.reverse.support ++ p.support.tail).Disjoint r.support.tail := by
    intro a ha hb
    rcases List.mem_append.mp ha with ha | ha
    · rw [Walk.support_reverse,List.mem_reverse] at ha
      exact dis (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr (List.mem_of_mem_tail hb))
    · have nx : a ≠ x := fun eq ↦ noStart hp (eq ▸ ha)
      have ny : a ≠ y := fun eq ↦ noStart hr (eq ▸ hb)
      exact out a (Or.inr (List.mem_of_mem_tail hb)) (inside a (List.mem_of_mem_tail ha) nx ny)
  apply Walk.IsPath.mk'
  rw [Walk.support_append,Walk.support_append,List.nodup_append']
  exact ⟨List.nodup_append'.mpr ⟨hl.reverse.support_nodup,hp.support_nodup.tail,left⟩,
    hr.support_nodup.tail,right⟩

/-- A finite gadget with an alternate path of positive length increment
and a uniform two-sided escape bound for the half-lazy kernel. -/
def HalfEscapeArc (s : ℕ) : Prop :=
  ∃ (T : Finset V) (u v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ T) ∧ q.length = p.length+s ∧
    ∃ ε > 0, ∀ k, ε ≤ halfEscapeMass G T u v k

theorem halfEscapeArc_join [DecidableEq V] {B T : Finset V} {x y u v : V}
    (l : G.Walk x u) (r : G.Walk y v) (p q : G.Walk x y)
    (hl : l.IsPath) (hr : r.IsPath) (hp : p.IsPath) (hq : q.IsPath)
    (sep : Disjoint l.support.toFinset r.support.toFinset)
    (out : ∀ z, z ∈ l.support ∨ z ∈ r.support → z ∉ B)
    (stay : ∀ z, z ∈ l.support ∨ z ∈ r.support → z ∈ T)
    (contain : insert x (insert y B) ⊆ T)
    (inside : ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ insert x (insert y B))
    {s : ℕ} (step : q.length = p.length+s)
    (mass : ∃ ε > 0, ∀ k, ε ≤ halfEscapeMass G T u v k) :
    HalfEscapeArc G s := by
  have inner (z : V) (hz : z ∈ p.support ∨ z ∈ q.support) (hx : z ≠ x) (hy : z ≠ y) :
      z ∈ B := by simpa [hx,hy] using inside z hz
  have within (w : G.Walk x y) (sub : ∀ z ∈ w.support, z ∈ T)
      (z : V) (hz : z ∈ ((l.reverse.append w).append r).support) : z ∈ T := by
    simp only [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hz
    rcases hz with (h | h) | h
    · exact stay z (Or.inl h)
    · exact sub z h
    · exact stay z (Or.inr h)
  refine ⟨T,u,v,_,_,shore_append_path G l r p hl hr hp sep out (fun z hz ↦ inner z (Or.inl hz)),
    shore_append_path G l r q hl hr hq sep out (fun z hz ↦ inner z (Or.inr hz)),?_,?_,mass⟩
  · intro z hz
    exact hz.elim (within p (fun a h ↦ contain (inside a (Or.inl h))) z)
      (within q (fun a h ↦ contain (inside a (Or.inr h))) z)
  · simp only [Walk.length_append,Walk.length_reverse,step]
    omega

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fact (∀ v, 0 < G.degree v)] [DecidableEq V]

omit [DecidableEq V] in
theorem halfEscapeArc_of_two_shore {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (degrees : ∀ v, 3 ≤ G.degree v)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    ∃ s, (s = 1 ∨ s = 2) ∧ HalfEscapeArc G s := by
  letI : DecidableEq V := Classical.decEq V
  let F := insert x (insert y B)
  letI : Fintype (F : Set V) := inferInstanceAs (Fintype ↥F)
  let A := G.induce (F : Set V)
  let a : (F : Set V) := ⟨x,by simp [F]⟩
  let b : (F : Set V) := ⟨y,by simp [F]⟩
  obtain ⟨size,hconn,del⟩ := shore.completion_twoConnected noShore
  obtain ⟨p,q,hp,hq,_,len⟩ := finiteRootedTwoPathTarget _ A a b
    (fun h ↦ shore.roots_ne (congrArg Subtype.val h)) size hconn del (fun z ha hb ↦
      shore.min_degree_three degrees z (fun h ↦ ha (Subtype.ext h)) (fun h ↦ hb (Subtype.ext h)))
  obtain ⟨s,small,step⟩ : ∃ s, (s = 1 ∨ s = 2) ∧ q.length = p.length+s := by
    rcases len with h | h
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨2,Or.inr rfl,h⟩
  obtain ⟨T,u,v,contain,⟨l,r,hl,hr,sep,out,stay⟩,mass⟩ :=
    exists_two_shore_uniform_escape G shore noShore transient meeting escape
  let inc := (Embedding.induce (G := G) (F : Set V)).toHom
  have support (w : A.Walk a b) (z : V) (hz : z ∈ (w.map inc).support) : z ∈ F := by
    rw [Walk.support_map] at hz
    obtain ⟨z',_,rfl⟩ := List.mem_map.mp hz
    exact z'.property
  refine ⟨s,small,halfEscapeArc_join G l r (p.map inc) (q.map inc) hl hr
    (Walk.map_isPath_of_injective (f := inc) Subtype.val_injective hp)
    (Walk.map_isPath_of_injective (f := inc) Subtype.val_injective hq) sep out stay contain
    (fun z hz ↦ hz.elim (support p z) (support q z)) (by simpa only [Walk.length_map] using step) mass⟩

omit [DecidableEq V] in
theorem halfEscapeArc_of_finite_two_cut (noShore : NoFiniteShore G 1)
    (twoCut : ¬ NoFiniteShore G 2) (degrees : ∀ v, 3 ≤ G.degree v)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    ∃ s, (s = 1 ∨ s = 2) ∧ HalfEscapeArc G s := by
  obtain ⟨B,x,y,shore⟩ := exists_twoVertexShore_of_not_noFiniteShore_two noShore twoCut
  exact halfEscapeArc_of_two_shore G shore noShore degrees transient meeting escape

end Erdos64.ExpanderDegreeMoments
