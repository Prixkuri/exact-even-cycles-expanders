import Erdos64.ForbiddenDistanceMoments
import Erdos64.PeelingDeficit

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph HighEvenGirth
open scoped Classical

/-- Degree-two marks in a graph before peeling. The bound allows forests,
isolated vertices and leaves. The short-cycle exclusion is phrased on
actual cycles so that it is vacuous on a forest. -/
theorem marked_count_before_peeling {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (M : Finset V) (R : Finset ℕ) (two : ∀ x ∈ M, F.degree x = 2) (one : 1 ∈ R)
    (pos : ∀ r ∈ R, 0 < r)
    (long : ∀ r ∈ R, ∀ v (p : F.Walk v v), p.IsCycle → 2*r < p.length)
    (exclude : ∀ r ∈ R, ∀ x ∈ M, ∀ y ∈ M, x ≠ y → ∀ p : F.Walk x y, p.IsPath → p.length ≠ 2*r) :
    let u := (Finset.univ.filter fun v => F.degree v ≤ 1).card
    let b := ((Finset.univ.filter fun v => F.degree v = 2) \ M).card
    (M.card:ℝ) ≤ 5*b + 11*u + F.edgeFinset.card * Real.exp (-((R.card:ℝ)/4 * Real.log 2)) := by
  classical
  intro u b
  obtain ⟨C⟩ := exists_peeledCore F
  letI := C.finite_vertex
  letI : Fintype C.Vertex := Fintype.ofFinite _
  let S := (Finset.univ : Finset C.Vertex).map C.inclusion.toEmbedding
  let Y := Finset.univ.filter (fun v => C.inclusion v ∈ M)
  let B := (Finset.univ.filter fun v => C.graph.degree v = 2) \ Y
  let T := Finset.univ.filter fun v => C.graph.degree v < F.degree (C.inclusion v)
  have unique (z) (x) (hx : x ∈ M) (y) (hy : y ∈ M) (a : F.Adj z x) (d : F.Adj z y) : x = y := by
    by_contra ne
    let p := Walk.cons a.symm (Walk.cons d Walk.nil)
    exact exclude 1 one x hx y hy ne p (by simp [p,Walk.cons_isPath_iff,ne,a.ne.symm,d.ne]) (by simp [p])
  have deficit : (∑ v, (2-F.degree v)) ≤ 2*u := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      show 2-F.degree v ≤ 2*(if F.degree v ≤ 1 then 1 else 0) by split <;> omega)
    simpa only [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] using h
  have budget := peeling_exception_count F C
  have tBound : T.card ≤ 2*u := (Nat.le_add_left ..).trans (budget.trans deficit)
  have outside := omitted_degree_two_marks F C M two unique
  have lost : (M \ S).card ≤ 3*u+b := by
    change (M \ S).card ≤ u+b+_ at outside
    omega
  have minC (v : C.Vertex) : 2 ≤ C.graph.degree v := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using C.minDegree v
  have cap (v : C.Vertex) : C.graph.degree v ≤ F.degree (C.inclusion v) := by
    simpa only [card_neighborSet_eq_degree] using Fintype.card_le_of_injective _ (C.inclusion.mapNeighborSet v).injective
  have original (v) (hv : v ∈ Y) : C.inclusion v ∈ M := (Finset.mem_filter.mp hv).2
  have markedTwo (v) (hv : v ∈ Y) : C.graph.degree v = 2 :=
    (cap v |>.trans_eq (two _ (original v hv))).antisymm (minC v)
  have kept : Y.map C.inclusion.toEmbedding = M ∩ S := by
    ext v
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_inter.mpr ⟨original x hx,Finset.mem_map.mpr ⟨x,by simp,rfl⟩⟩
    · intro h
      obtain ⟨hm,hs⟩ := Finset.mem_inter.mp h
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hs
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨by simp,hm⟩,rfl⟩
  have split : (M \ S).card + Y.card = M.card := by
    rw [← Finset.card_map (f := C.inclusion.toEmbedding),kept]
    exact Finset.card_sdiff_add_card_inter M S
  have bBound : B.card ≤ b+2*u := by
    let B₀ := (Finset.univ.filter fun v => F.degree v = 2) \ M
    have sub : B.map C.inclusion.toEmbedding ⊆ B₀ ∪ T.map C.inclusion.toEmbedding := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨h2,off⟩ := Finset.mem_sdiff.mp hx
      have eq := (Finset.mem_filter.mp h2).2
      by_cases orig : F.degree (C.inclusion x) = 2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨by simp,orig⟩,
          fun h => off (Finset.mem_filter.mpr ⟨by simp,h⟩)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr
          ⟨by simp,by have := cap x; omega⟩,rfl⟩)
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    simp only [Finset.card_map] at h
    exact h.trans (Nat.add_le_add_left tBound _)
  let e := Real.exp (-((R.card:ℝ)/4 * Real.log 2))
  have ep : 0 ≤ e := (Real.exp_pos _).le
  have keepBound : (Y.card:ℝ) ≤ 4*(B.card:ℝ)+F.edgeFinset.card*e := by
    cases isEmpty_or_nonempty C.Vertex with
    | inl empty => simpa [Y] using (by positivity : (0:ℝ) ≤ 4*(B.card:ℝ)+F.edgeFinset.card*e)
    | inr non =>
      obtain ⟨v,p,hp,len⟩ := C.graph.exists_girth_eq_length.mpr (not_acyclic_of_min_two minC)
      have h := forbidden_distance_mark_bound C.graph Y R minC markedTwo pos
        (fun r hr => by simpa [len] using long r hr _ _ (hp.map C.inclusion.injective (f := C.inclusion.toHom)))
        (fun r hr x hx y hy ne q path l => exclude r hr _ (original _ hx) _ (original _ hy)
          (C.inclusion.injective.ne ne) _ (Walk.map_isPath_of_injective (f := C.inclusion.toHom) C.inclusion.injective path)
          ((Walk.length_map ..).trans l))
      have card := Fintype.card_le_of_injective _ (Embedding.mapEdgeSet C.inclusion).injective
      have edgeBound : C.graph.edgeFinset.card ≤ F.edgeFinset.card := by
        simpa only [← Set.toFinset_card] using card
      apply h.trans (max_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ep)) ?_)
      have mul := mul_le_mul_of_nonneg_right (by exact_mod_cast edgeBound : (C.graph.edgeFinset.card:ℝ) ≤ F.edgeFinset.card) ep
      linarith [show (0:ℝ) ≤ B.card by positivity]
  have h₁ : ((M \ S).card:ℝ) ≤ 3*u+b := by exact_mod_cast lost
  have h₂ : (B.card:ℝ) ≤ b+2*u := by exact_mod_cast bBound
  have h₃ : ((M \ S).card:ℝ)+Y.card = M.card := by exact_mod_cast split
  change (M.card:ℝ) ≤ 5*b+11*u+F.edgeFinset.card*e
  linarith only [h₁,h₂,h₃,keepBound]

/-- Applying the peeling estimate at the actual radii 1,3,7,...,2^q−1
used by the path-packing argument. The short-cycle test has just one cutoff. -/
theorem dyadic_marked_count {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (M : Finset V) (q : ℕ) (hq : 0 < q) (two : ∀ x ∈ M, F.degree x = 2)
    (long : ∀ v (p : F.Walk v v), p.IsCycle → 2^(q+1) < p.length)
    (exclude : ∀ i < q, ∀ x ∈ M, ∀ y ∈ M, x ≠ y →
      ∀ p : F.Walk x y, p.IsPath → p.length+2 ≠ 2^(i+2)) :
    let u := (Finset.univ.filter fun v => F.degree v ≤ 1).card
    let b := ((Finset.univ.filter fun v => F.degree v = 2) \ M).card
    (M.card:ℝ) ≤ 5*b+11*u+F.edgeFinset.card*Real.exp (-((q:ℝ)/4 * Real.log 2)) := by
  classical
  let r (i : ℕ) := 2^(i+1)-1
  let R := (Finset.range q).image r
  have power (i) : r i + 1 = 2^(i+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have inject : Function.Injective r := by
    intro i j eq
    have h : 2^(i+1) = 2^(j+1) := (power i).symm.trans ((congrArg (·+1) eq).trans (power j))
    have := (Nat.pow_right_injective (by decide : 2 ≤ 2)) h
    omega
  have count : R.card = q := (Finset.card_image_of_injective _ inject).trans (Finset.card_range _)
  have start : 1 ∈ R := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hq,rfl⟩
  have dbl (i) : 2*r i+2 = 2^(i+2) := by
    rw [pow_succ (n := i+1)]
    have := power i
    omega
  have h := marked_count_before_peeling F M R two start (fun s hs => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i+1 by omega)
    have := power i
    omega) (fun s hs v p cyc => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      have lt := Finset.mem_range.mp hi
      have up := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+2 ≤ q+1 by omega)
      have := dbl i
      exact lt_of_le_of_lt (by omega) (long _ _ cyc)) (fun s hs x hx y hy ne p path len => by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
        exact exclude i (Finset.mem_range.mp hi) x hx y hy ne p path (len ▸ dbl i))
  simpa only [count] using h

end Erdos64.FixedOrdinaryGirth
