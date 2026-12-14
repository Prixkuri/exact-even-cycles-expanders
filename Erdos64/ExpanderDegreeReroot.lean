import Erdos64.ExpanderDegreeDenseWindows

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private ballFinset mem_ballFinset from Erdos64.ExpanderRootedBallLaws

theorem card_ballFinset_le_local {V : Type*} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (o : V) (r : ℕ) (cap : ∀ x, G.edist o x ≤ (r : ENat) → G.degree x ≤ D) :
    (ballFinset G o r).card ≤ rootedBallBound D r := by
  classical
  induction r generalizing o with
  | zero =>
    have eq : ballFinset G o 0 = {o} := by
      ext x
      simp only [mem_ballFinset, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
        mem_singleton]
      exact eq_comm
    simp [eq, rootedBallBound]
  | succ r ih =>
    have sub : ballFinset G o (r + 1) ⊆
        insert o ((G.neighborFinset o).biUnion (fun v ↦ ballFinset G v r)) := by
      intro x hx
      have h := mem_ballFinset.mp hx
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.coe_ne_top _) h)
      have len : p.length ≤ r + 1 := by exact_mod_cast hp.trans_le h
      cases p with
      | nil => exact mem_insert_self _ _
      | cons adj rest =>
        refine mem_insert_of_mem (mem_biUnion.mpr ⟨_, (G.mem_neighborFinset o _).mpr adj, ?_⟩)
        have tail : rest.length ≤ r := by simpa using len
        exact mem_ballFinset.mpr (rest.edist_le.trans (by exact_mod_cast tail))
    calc
      _ ≤ (insert o ((G.neighborFinset o).biUnion fun v ↦ ballFinset G v r)).card :=
        card_le_card sub
      _ ≤ _ := by
        have hu := card_biUnion_le_card_mul (G.neighborFinset o)
          (fun v ↦ ballFinset G v r) (rootedBallBound D r) (fun v hv ↦ ih v (fun x hx ↦ cap x (by
            have edge := (G.mem_neighborFinset o v).mp hv
            have one := G.edist_triangle (u := o) (v := v) (w := x)
            rw [edist_eq_one_iff_adj.mpr edge] at one
            simpa [Nat.cast_succ,add_comm] using one.trans (add_le_add_left hx 1))))
        have hd := Nat.mul_le_mul_right (rootedBallBound D r)
          (by simpa using cap o (by simp) : (G.neighborFinset o).card ≤ D)
        have hInsert := card_insert_le o ((G.neighborFinset o).biUnion fun v ↦ ballFinset G v r)
        rw [rootedBallBound]
        omega

/-- The arc starts at the sampled vertex. Only its radius 2B neighborhood
is required to have bounded degree. -/
def HalfPortAt {V : Type} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (u : V) (B D s k : ℕ) : Prop :=
  (∀ v, G.edist u v ≤ ((2*B : ℕ) : ENat) → G.degree v ≤ D) ∧
  ∃ (A : Finset V) (v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length+s ∧
    p.length+q.length ≤ B ∧ A.card ≤ B ∧ (∀ z ∈ A, G.edist u z ≤ ((2*B : ℕ) : ENat)) ∧
    1 / ((B : ℝ) + 1) ≤ halfEscapeMass G A u v k

/-- Recenter from a bounded-degree witness ball to a true short-arc start.
The inverse image of a start is confined to a degree-bounded ball. -/
theorem reroot_halfWindow_mass {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (mind : ∀ v, 3 ≤ G.degree v) (B D s k : ℕ) :
    (∑ w ∈ univ.filter (fun w ↦
      (∀ v, G.edist w v ≤ ((3*B : ℕ) : ENat) → G.degree v ≤ D) ∧ HalfWindowIncrement G w B s k),
      degreeMass G w) ≤ ((D:ℝ)+1)*(rootedBallBound D B : ℝ) *
        ∑ u ∈ univ.filter (fun u ↦ HalfPortAt G u B D s k), degreeMass G u := by
  classical
  let C := univ.filter (fun w ↦
    (∀ v, G.edist w v ≤ ((3*B : ℕ) : ENat) → G.degree v ≤ D) ∧ HalfWindowIncrement G w B s k)
  let P := univ.filter (fun u ↦ HalfPortAt G u B D s k)
  have cover : C ⊆ P.biUnion (fun u ↦ ballFinset G u B) := by
    intro w hw
    obtain ⟨cap,A,u,v,p,q,hp,hq,sp,sq,len,sz,card,rad,mass⟩ := (mem_filter.mp hw).2
    have near := rad u (sp u p.start_mem_support)
    have dist (v : V) {r : ℕ} (h : G.edist u v ≤ (r : ENat)) :
        G.edist w v ≤ ((B+r : ℕ) : ENat) := by
      simpa only [Nat.cast_add] using G.edist_triangle.trans (add_le_add near h)
    have rad' (z) (hz : z ∈ A) : G.edist u z ≤ ((2*B : ℕ) : ENat) := by
      have hu : G.edist u w ≤ (B : ENat) := (G.edist_comm ..) ▸ near
      simpa [two_mul,Nat.cast_add] using (G.edist_triangle (u := u) (v := w) (w := z)).trans
        (add_le_add hu (rad z hz))
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,fun z hz ↦
      cap z (by simpa only [show B+2*B = 3*B by omega] using dist z hz),
      A,v,p,q,hp,hq,sp,sq,len,sz,card,rad',mass⟩,mem_ballFinset.mpr ((G.edist_comm ..) ▸ near)⟩
  have count : C.card ≤ P.card * rootedBallBound D B := by
    apply (card_le_card cover).trans
    apply card_biUnion_le_card_mul
    intro u hu
    apply card_ballFinset_le_local
    intro v hv
    exact (mem_filter.mp hu).2.1 v (hv.trans (by exact_mod_cast (show B ≤ 2*B by omega)))
  have vp : 0 < volume G := sum_pos
    (fun w _ ↦ by exact_mod_cast ((Nat.zero_lt_succ 2).trans_le (mind w))) univ_nonempty
  have upper : ∑ w ∈ C,degreeMass G w ≤ C.card * ((D:ℝ)+1) / volume G := by
    simp only [degreeMass,← sum_div]
    apply div_le_div_of_nonneg_right _ vp.le
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w hw
    have small := (mem_filter.mp hw).2.1 w (by simp)
    exact (Nat.cast_le.mpr small).trans (by linarith)
  have lower : (P.card : ℝ) / volume G ≤ ∑ u ∈ P,degreeMass G u := by
    simp only [degreeMass,← sum_div]
    apply div_le_div_of_nonneg_right _ vp.le
    rw [show (P.card : ℝ) = ∑ _ ∈ P, (1:ℝ) by simp]
    exact sum_le_sum (fun u _ ↦ by exact_mod_cast (show 1 ≤ G.degree u by have := mind u; omega))
  have rc : (C.card : ℝ) ≤ P.card * (rootedBallBound D B : ℝ) := by exact_mod_cast count
  refine upper.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lower (by positivity)))
  calc
    _ ≤ (P.card * (rootedBallBound D B : ℝ)) * ((D:ℝ)+1) / volume G :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rc (by positivity)) vp.le
    _ = _ := by ring

open Filter Topology in
theorem exists_degree_dense_half_ports {α A η h : ℝ} {m : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (he : 0 < η) (hp : 0 < h)
    {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))] (H : ∀ i, SimpleGraph (Fin (n i)))
    (mind : ∀ i v, 3 ≤ (H i).degree v)
    (mom : ∀ i, (∑ v, ((H i).degree v : ℝ)^(1+α)) ≤ A*n i)
    (dense : ∀ i, η*n i ≤ ((univ.filter (fun v ↦ RootOnShortCycle (H i) v m)).card : ℝ))
    (orders : Tendsto n atTop atTop) (conn : ∀ i, (H i).Connected)
    (deleted : ∀ i v, ((H i).induce ({v}ᶜ : Set (Fin (n i)))).Connected)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard) :
    ∃ (f : ℕ → ℕ) (S : Finset ℕ) (B D : ℕ) (δ : ℝ), StrictMono f ∧ S.Nonempty ∧
      (S.gcd id = 1 ∨ S.gcd id = 2) ∧ (∀ s ∈ S, 0 < s) ∧ 0 < δ ∧ ∀ k, ∀ᶠ i in Filter.atTop,
        ∀ s ∈ S, δ ≤ ∑ u ∈ univ.filter (fun u ↦ HalfPortAt (H (f i)) u B D s k),
          degreeMass (H (f i)) u := by
  obtain ⟨f,S,B,D,ε,hf,ne,gcd,ep,lower⟩ :=
    exists_degree_dense_bounded_neighborhood_windows ha hl he hp H mind mom dense orders conn deleted expand
  let c : ℝ := ((D : ℝ)+1)*(rootedBallBound D B : ℝ)
  have cb : 0 < rootedBallBound D B := by cases B <;> simp [rootedBallBound]
  have cp : 0 < c := by dsimp [c]; positivity
  have spos (s) (hs : s ∈ S) : 0 < s := by
    obtain ⟨i,hi⟩ := (lower 0).exists
    by_contra hn
    have empty : (univ.filter (fun w ↦
          (∀ v, (H (f i)).edist w v ≤ ((3*B : ℕ) : ENat) → (H (f i)).degree v ≤ D) ∧
          ∀ t ∈ S, 0 < t ∧ HalfWindowIncrement (H (f i)) w B t 0)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun w hw ↦ hn ((mem_filter.mp hw).2.2 s hs).1
    rw [empty,sum_empty] at hi
    exact ep.not_ge hi
  refine ⟨f,S,B,D,ε/c,hf,ne,gcd,spos,div_pos ep cp,fun k ↦ ?_⟩
  filter_upwards [lower k] with i hi
  intro s hs
  let G := H (f i)
  have vp : 0 < volume G := sum_pos
    (fun w _ ↦ by exact_mod_cast ((Nat.zero_lt_succ 2).trans_le (mind (f i) w))) univ_nonempty
  have sub : (univ.filter fun w ↦
      (∀ v, G.edist w v ≤ ((3*B : ℕ) : ENat) → G.degree v ≤ D) ∧
        ∀ t ∈ S, 0 < t ∧ HalfWindowIncrement G w B t k) ⊆
      (univ.filter fun w ↦
      (∀ v, G.edist w v ≤ ((3*B : ℕ) : ENat) → G.degree v ≤ D) ∧
        HalfWindowIncrement G w B s k) := by
    intro w hw
    obtain ⟨_,cap,all⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,cap,(all s hs).2⟩
  have compare := sum_le_sum_of_subset_of_nonneg (f := degreeMass G) sub
    (fun w _ _ ↦ div_nonneg (Nat.cast_nonneg _) vp.le)
  apply (div_le_iff₀ cp).mpr
  rw [mul_comm]
  refine hi.trans (compare.trans ?_)
  have bd := reroot_halfWindow_mass G (mind (f i)) B D s k
  unfold c
  convert bd using 1
  all_goals congr 1
  all_goals ext w <;> simp

end Erdos64.ExpanderDegreeMoments

