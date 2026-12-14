import Erdos64.ExpanderDegreeEscapeCutoff

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles MeasureTheory Filter
open scoped Classical ENNReal

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fact (∀ v, 0 < G.degree v)]

def FiniteMeet (a b : ℕ → V) : Prop := Set.Finite {p : ℕ × ℕ | a p.1 = b p.2}

def TransientTrace (G : SimpleGraph V) (u : V) (z : ℕ → V) : Prop :=
  z 0 = u ∧ (∀ i, z i = z (i+1) ∨ G.Adj (z i) (z (i+1))) ∧
    ∀ S : Finset V, ∃ k : ℕ, ∀ t > k, z t ∉ S

def CanAddTrace (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [Fact (∀ v, 0 < G.degree v)] (z : ℕ → V) : Prop :=
  ∀ v, ∀ᵐ w ∂halfPathMeasure G v, FiniteMeet z w

theorem ae_canAddTrace
    (finite : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (u : V) : ∀ᵐ z ∂halfPathMeasure G u, CanAddTrace G z := by
  apply ae_all_iff.mpr
  intro v
  letI := halfPath_probability G u
  letI := halfPath_probability G v
  exact Measure.ae_ae_of_ae_prod (finite u v)

theorem choose_trace_for_extension
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (finite : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (u : V) (A : Finset V) (prior : List (ℕ → V))
    (good : ∀ z ∈ prior, CanAddTrace G z)
    (positive : 0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ A}) :
    ∃ z, TransientTrace G u z ∧ CanAddTrace G z ∧
      (∀ w ∈ prior, FiniteMeet w z) ∧ ∀ i, z (i+1) ∉ A := by
  have others : ∀ᵐ z ∂halfPathMeasure G u, ∀ w ∈ prior, FiniteMeet w z := by
    have aux (w : {w // w ∈ prior}) : ∀ᵐ z ∂halfPathMeasure G u, FiniteMeet w.val z :=
      good w w.property u
    letI : Finite {w // w ∈ prior} := prior.finite_toSet
    filter_upwards [ae_all_iff.mpr aux] with z hz
    exact fun w hw ↦ hz ⟨w,hw⟩
  by_contra absent
  have outside : ∀ᵐ z ∂halfPathMeasure G u, ¬ (∀ i, z (i+1) ∉ A) := by
    filter_upwards [transient u,ae_canAddTrace G finite u,others] with z hz can meets avoid
    exact absent ⟨z,hz,can,meets,avoid⟩
  exact positive.ne' (by simpa only [ae_iff,not_not] using outside)

theorem exists_two_shore_trace_family [DecidableEq V] {B : Finset V} {x y : V}
    (shore : IsTwoVertexShore G B x y) (noShore : NoFiniteShore G 1)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (finite : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    ∃ paths : List (ℕ → V), paths.Pairwise FiniteMeet ∧
      (∀ w ∈ paths, (w 0 = x ∨ w 0 = y) ∧ TransientTrace G (w 0) w ∧
        ∀ i, w (i+1) ∉ insert x (insert y B)) ∧
      ∀ a, ∃ w ∈ paths, a ∉ Set.range w := by
  classical
  let A := insert x (insert y B)
  have select (a : V) (paths : List (ℕ → V)) (good : ∀ w ∈ paths, CanAddTrace G w) :
      ∃ w, (w 0 = x ∨ w 0 = y) ∧ TransientTrace G (w 0) w ∧ CanAddTrace G w ∧
        (∀ z ∈ paths, FiniteMeet z w) ∧ (∀ i, w (i+1) ∉ A) ∧ a ∉ Set.range w := by
    obtain ⟨r,root,off,many⟩ := shore.infinite_external_reach noShore {a} (by simp)
    obtain ⟨w,valid,can,meet,safe⟩ := choose_trace_for_extension G transient finite r
      (insert x (insert y (B ∪ {a}))) paths good (escape _ _ many)
    refine ⟨w,valid.1 ▸ root,?_,can,meet,?_,?_⟩
    · exact valid.1 ▸ valid
    · intro i h
      apply safe i
      simp only [A,Finset.mem_insert] at h
      simp only [Finset.mem_insert,Finset.mem_union]
      tauto
    · rintro ⟨i,hi⟩
      cases i with
      | zero => exact off (by simp [← hi,valid.1])
      | succ i => exact safe i (by simp [hi])
  obtain ⟨p,pr,pv,pc,_,ps,_⟩ := select y [] (by simp)
  obtain ⟨q,qr,qv,qc,pq,qs,_⟩ := select x [p] (by simpa)
  have meet := pq p (by simp)
  let C : Finset V := (meet.image (fun i : ℕ × ℕ ↦ p i.1)).toFinset
  let good (w : ℕ → V) := (w 0 = x ∨ w 0 = y) ∧ TransientTrace G (w 0) w ∧
    CanAddTrace G w ∧ ∀ i, w (i+1) ∉ A
  have cover (T : Finset V) : ∃ paths : List (ℕ → V), paths.Pairwise FiniteMeet ∧
      (∀ w ∈ paths, good w) ∧ (∀ a, (∀ w ∈ paths, a ∈ Set.range w) → a ∈ C ∧ a ∉ T) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨[p,q],by simpa using meet, ?_, ?_⟩
      · simp [good,pr,pv,pc,ps,qr,qv,qc,qs]
      · intro a ha
        obtain ⟨s,hs⟩ := ha p (by simp)
        obtain ⟨t,ht⟩ := ha q (by simp)
        refine ⟨?_,by simp⟩
        dsimp only [C]
        rw [Set.Finite.mem_toFinset]
        exact ⟨(s,t),hs.trans ht.symm,hs⟩
    | @insert a T _ ih =>
      obtain ⟨paths,pairs,all,small⟩ := ih
      obtain ⟨w,wr,wv,wc,wm,ws,wa⟩ := select a paths (fun z hz ↦ (all z hz).2.2.1)
      refine ⟨paths ++ [w],?_,?_,?_⟩
      · simpa [List.pairwise_append,pairs] using wm
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact all z hz
        · obtain rfl : z = w := by simpa using hz
          exact ⟨wr,wv,wc,ws⟩
      · intro b hb
        obtain ⟨bc,bt⟩ := small b (fun z hz ↦ hb z (List.mem_append_left _ hz))
        have ne : b ≠ a := fun eq ↦ wa (eq ▸ hb w (by simp))
        exact ⟨bc,by simp [ne,bt]⟩
  obtain ⟨paths,pairs,all,empty⟩ := cover C
  refine ⟨paths,pairs,fun w hw ↦ ⟨(all w hw).1,(all w hw).2.1,(all w hw).2.2.2⟩,?_⟩
  intro a
  by_contra! bad
  exact (empty a bad).2 (empty a bad).1

end Erdos64.ExpanderDegreeMoments
