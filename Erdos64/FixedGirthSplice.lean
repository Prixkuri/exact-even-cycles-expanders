import Erdos64.FixedGirthCenters

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Each occurrence of a step is a separate component whose longer arc
can be selected. The protected set contains every resulting route. -/
def AdjustableChain (G : SimpleGraph V) (u v : V) (core : Finset V)
    (base : ℕ) (steps : List ℕ) : Prop :=
  ∀ s : List ℕ, s.Sublist steps → ∃ p : G.Walk u v, p.IsPath ∧
    p.length = base+s.sum ∧ ∀ x ∈ p.support, x ∈ core

omit [DecidableEq V] in
theorem AdjustableChain.reverse {u v : V} {C : Finset V} {l : ℕ} {d : List ℕ}
    (chain : AdjustableChain G u v C l d) : AdjustableChain G v u C l d := by
  intro s hs
  obtain ⟨p,hp,len,sub⟩ := chain s hs
  exact ⟨p.reverse,hp.reverse,by simpa using len,fun x hx => sub x (by simpa using hx)⟩

/-- The two alternative routes supplied by the reservoir construction
give one independently selectable component. -/
theorem ReservoirPair.chain {H : Finset V} {k R l d M : ℕ}
    (B : ReservoirPair G H k R l (l+d) M) :
    AdjustableChain G B.left.val B.right.val
      (B.route₁.support.toFinset ∪ B.route₂.support.toFinset) (B.extra+l) [d] := by
  intro s hs
  cases s with
  | nil =>
    exact ⟨B.route₁,B.simple₁,by simpa using B.length₁,
      fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)⟩
  | cons a t =>
    have len := hs.length_le
    have empty : t = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst t
    have eq : a = d := by simpa using hs.subset (List.mem_cons_self ..)
    subst a
    exact ⟨B.route₂,B.simple₂,by simpa [Nat.add_assoc] using B.length₂,
      fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx)⟩

/-- A fixed bridge between disjoint protected cores preserves all
independent arc choices, including the all-short and all-long choices. -/
theorem AdjustableChain.splice {u v w z : V} {C D : Finset V} {a b : ℕ} {i j : List ℕ}
    (left : AdjustableChain G u v C a i) (right : AdjustableChain G w z D b j)
    (bridge : G.Walk v w) (simple : bridge.IsPath) (dis : Disjoint C D)
    (fromC : ∀ x ∈ bridge.support, x ∈ C → x = v)
    (toD : ∀ x ∈ bridge.support, x ∈ D → x = w) :
    AdjustableChain G u z (C ∪ bridge.support.toFinset ∪ D) (a+bridge.length+b) (i++j) := by
  intro s hs
  obtain ⟨s,t,rfl,si,tj⟩ := List.sublist_append_iff.mp hs
  obtain ⟨p,hp,lp,cp⟩ := left s si
  obtain ⟨q,hq,lq,dq⟩ := right t tj
  have first := HighEvenGirth.append_paths p bridge hp simple (fun x hx hb => fromC x hb (cp x hx))
  refine ⟨(p.append bridge).append q,HighEvenGirth.append_paths _ q first hq ?_,?_,?_⟩
  · intro x hx hy
    rcases (Walk.mem_support_append_iff ..).mp hx with h|h
    · exact False.elim (Finset.disjoint_left.mp dis (cp x h) (dq x hy))
    · exact toD x h (dq x hy)
  · simp only [Walk.length_append,List.sum_append,lp,lq]
    omega
  · intro x hx
    rcases (Walk.mem_support_append_iff ..).mp hx with h|h
    · rcases (Walk.mem_support_append_iff ..).mp h with f|f
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (cp x f))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr f))
    · exact Finset.mem_union_right _ (dq x h)

/-- Only the internal vertices of a bridge can add to the combined
core size. Both endpoints are already counted by the two old cores. -/
theorem splice_core_card {v w : V} (C D : Finset V) (p : G.Walk v w)
    (hc : v ∈ C) (hd : w ∈ D) (dis : Disjoint C D) (simple : p.IsPath) :
    (C ∪ p.support.toFinset ∪ D).card + 1 ≤ C.card + D.card + p.length := by
  let E := C ∪ D
  have ne : v ≠ w := fun eq => Finset.disjoint_left.mp dis hc (eq ▸ hd)
  have both : ({v,w} : Finset V) ⊆ E ∩ p.support.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|endpt
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hc,by simp⟩
    · obtain rfl := Finset.mem_singleton.mp endpt
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hd,by simp⟩
  have lower := Finset.card_le_card both
  simp [ne] at lower
  have count := Finset.card_union_add_card_inter E p.support.toFinset
  have size : p.support.toFinset.card = p.length+1 := by
    rw [List.toFinset_card_of_nodup simple.support_nodup,Walk.length_support]
  have cap : E.card ≤ C.card+D.card := Finset.card_union_le .. 
  have reorder : C ∪ p.support.toFinset ∪ D = E ∪ p.support.toFinset := by
    dsimp [E]; ac_rfl
  rw [reorder]
  omega

omit [DecidableEq V] in
/-- Extend a connector between contact vertices back to the two roots.
Only vertices on the two chosen internal paths enter the fixed bridge. -/
theorem bridge_between_roots {F E : Finset V} (dis : Disjoint F E)
    {u a : ↥F} {v b : ↥E} (left : (G.induce (F : Set V)).Walk u a)
    (right : (G.induce (E : Set V)).Walk b v) (q : G.Walk a.val b.val)
    (hl : left.IsPath) (hr : right.IsPath) (hq : q.IsPath)
    (atF : ∀ x ∈ q.support, x ∈ F → x = a.val)
    (atE : ∀ x ∈ q.support, x ∈ E → x = b.val)
    (C D : Finset V) (rootF : ∀ x ∈ F, x ∈ C → x = u.val)
    (rootE : ∀ x ∈ E, x ∈ D → x = v.val) (farF : Disjoint F D) (farE : Disjoint E C)
    (avoid : ∀ x ∈ q.support, x ∉ C ∧ x ∉ D) :
    ∃ p : G.Walk u.val v.val, p.IsPath ∧ p.length = left.length+q.length+right.length ∧
      (∀ x ∈ p.support, x ∈ C → x = u.val) ∧ (∀ x ∈ p.support, x ∈ D → x = v.val) ∧
      ∀ x ∈ p.support, x ∈ F ∨ x ∈ q.support ∨ x ∈ E := by
  let f := SimpleGraph.Embedding.induce (G := G) (F : Set V)
  let e := SimpleGraph.Embedding.induce (G := G) (E : Set V)
  let l := left.map f.toHom
  let r := right.map e.toHom
  have inside {U : Finset V} {s t : ↥U} (w : (G.induce (U : Set V)).Walk s t) :
      ∀ x ∈ (w.map (SimpleGraph.Embedding.induce (G := G) (U : Set V)).toHom).support, x ∈ U := by
    intro x hx
    rw [Walk.support_map,List.mem_map] at hx
    obtain ⟨y,_,rfl⟩ := hx
    exact y.property
  have first := HighEvenGirth.append_paths l q ((Walk.map_isPath_iff_of_injective f.injective).mpr hl)
    hq (fun x hx h => atF x h (inside left x hx))
  let p := (l.append q).append r
  have cover (x) (hx : x ∈ p.support) : x ∈ F ∨ x ∈ q.support ∨ x ∈ E := by
    rcases (Walk.mem_support_append_iff ..).mp hx with h|h
    · exact ((Walk.mem_support_append_iff ..).mp h).imp (inside left x) Or.inl
    · exact Or.inr (Or.inr (inside right x h))
  refine ⟨p,HighEvenGirth.append_paths _ r first ((Walk.map_isPath_iff_of_injective e.injective).mpr hr) ?_,
    by simp [p,l,r],?_,?_,cover⟩
  · intro x hx hy
    rcases (Walk.mem_support_append_iff ..).mp hx with h|h
    · exact False.elim (Finset.disjoint_left.mp dis (inside left x h) (inside right x hy))
    · exact atE x h (inside right x hy)
  · intro x hx hc
    rcases cover x hx with h|h|h
    · exact rootF x h hc
    · exact False.elim ((avoid x h).1 hc)
    · exact False.elim (Finset.disjoint_left.mp farE h hc)
  · intro x hx hd
    rcases cover x hx with h|h|h
    · exact False.elim (Finset.disjoint_left.mp farF h hd)
    · exact False.elim ((avoid x h).2 hd)
    · exact rootE x h hd

/-- First crossing of the length threshold. The predicate retains the
geometric invariants of the partial construction. Its indices count
joins, twice the midpoint, and protected vertices. The extension
hypothesis is needed only below the threshold and within the budget. -/
theorem first_chain_crossing (built : ℕ → ℕ → ℕ → Prop)
    (initial used threshold stride cost : ℕ) (seed : built 0 initial used)
    (below : initial < threshold)
    (extend : ∀ n mid z, built n mid z → mid < threshold → initial+n ≤ mid →
      z ≤ used+n*cost → ∃ mid' z', built (n+1) mid' z' ∧
        mid < mid' ∧ mid' ≤ mid+stride ∧ z' ≤ z+cost) :
    ∃ n mid z, built n mid z ∧ 0 < n ∧ n ≤ threshold-initial ∧
      threshold ≤ mid ∧ mid < threshold+stride ∧
      threshold ≤ initial+n*stride ∧ z ≤ used+n*cost := by
  have finish (fuel n mid z : ℕ) (remaining : threshold-mid ≤ fuel)
      (state : built n mid z) (small : mid < threshold) (lo : initial+n ≤ mid)
      (hi : mid ≤ initial+n*stride) (size : z ≤ used+n*cost) :
      ∃ j m v, built j m v ∧ 0 < j ∧ j ≤ threshold-initial ∧
        threshold ≤ m ∧ m < threshold+stride ∧
        threshold ≤ initial+j*stride ∧ v ≤ used+j*cost := by
    induction fuel generalizing n mid z with
    | zero => omega
    | succ fuel ih =>
      obtain ⟨next,z',step,inc,upper,added⟩ := extend n mid z state small lo size
      have hi' : next ≤ initial+(n+1)*stride := by rw [Nat.succ_mul]; omega
      have size' : z' ≤ used+(n+1)*cost := by rw [Nat.succ_mul]; omega
      by_cases hit : threshold ≤ next
      · exact ⟨n+1,next,z',step,by omega,by omega,hit,by omega,hit.trans hi',size'⟩
      · exact ih (n+1) next z' (by omega) step (by omega) (by omega) hi' size'
  exact finish _ 0 initial used le_rfl seed below (by simp) (by simp) (by simp)

/-- The paper's s^6 lower bound for the number of joins and s^12 upper
bound for occupied vertices, with a common constant for per-join costs.
Here threshold is twice the desired midpoint. -/
theorem chain_crossing_scale {s K : ℝ} {threshold initial stride cost used n z : ℕ}
    (hs : 1 ≤ s) (hK : 0 ≤ K)
    (target : s^9 ≤ 8*(threshold:ℝ)) (initialSmall : 2*initial ≤ threshold)
    (bounded : (threshold:ℝ) ≤ s^9)
    (speed : (stride:ℝ) ≤ K*s^3) (charge : (cost:ℝ) ≤ K*s^3)
    (startup : (used:ℝ) ≤ K*s^3)
    (steps : n ≤ threshold-initial) (hit : threshold ≤ initial+n*stride)
    (occupied : z ≤ used+n*cost) :
    s^6 ≤ 16*K*n ∧ (z:ℝ) ≤ 2*K*s^12 := by
  have pos : 0 < s := by linarith
  have ns : (n:ℝ) ≤ s^9 :=
    (by exact_mod_cast (steps.trans (Nat.sub_le threshold initial)) : (n:ℝ) ≤ threshold).trans bounded
  have t : (threshold:ℝ) ≤ initial+(n:ℝ)*stride := by exact_mod_cast hit
  have i : 2*(initial:ℝ) ≤ threshold := by exact_mod_cast initialSmall
  have occ : (z:ℝ) ≤ used+(n:ℝ)*cost := by exact_mod_cast occupied
  constructor
  · apply le_of_mul_le_mul_right (a := s^3) _ (pow_pos pos 3)
    nlinarith only [target,t,i,mul_le_mul_of_nonneg_left speed (Nat.cast_nonneg n)]
  · have prod := mul_le_mul ns charge (Nat.cast_nonneg cost) (pow_nonneg pos.le 9)
    have cmp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (show 3 ≤ 12 by decide)) hK
    nlinarith only [occ,startup,prod,cmp]

/-- Keep any prescribed number of switches of each allowed size, in
their original order along the chain. -/
private theorem select_steps (d : List ℕ) (a b c : ℕ)
    (ha : a ≤ d.count 1) (hb : b ≤ d.count 2) (hc : c ≤ d.count 4) :
    ∃ s : List ℕ, s.Sublist d ∧ s.sum = a+2*b+4*c := by
  induction d generalizing a b c with
  | nil =>
    simp at ha hb hc
    exact ⟨[],List.Sublist.refl _,by simp [ha,hb,hc]⟩
  | cons x t ih =>
    by_cases useOne : x = 1 ∧ 0 < a
    · obtain ⟨rfl,apos⟩ := useOne
      simp at ha hb hc
      obtain ⟨s,sub,eq⟩ := ih (a-1) b c (by omega) hb hc
      exact ⟨1::s,sub.cons_cons _,by simp [eq]; omega⟩
    by_cases useTwo : x = 2 ∧ 0 < b
    · obtain ⟨rfl,bpos⟩ := useTwo
      simp at ha hb hc
      obtain ⟨s,sub,eq⟩ := ih a (b-1) c ha (by omega) hc
      exact ⟨2::s,sub.cons_cons _,by simp [eq]; omega⟩
    by_cases useFour : x = 4 ∧ 0 < c
    · obtain ⟨rfl,cpos⟩ := useFour
      simp at ha hb hc
      obtain ⟨s,sub,eq⟩ := ih a b (c-1) ha hb (by omega)
      exact ⟨4::s,sub.cons_cons _,by simp [eq]; omega⟩
    have skip (v n : ℕ) (no : ¬ (x = v ∧ 0 < n)) (cnt : n ≤ (x::t).count v) : n ≤ t.count v := by
      by_cases eq : x = v
      · have : n = 0 := by omega
        simp [this]
      · simpa [List.count_cons,eq,beq_iff_eq] using cnt
    obtain ⟨s,sub,eq⟩ := ih a b c (skip _ _ useOne ha) (skip _ _ useTwo hb) (skip _ _ useFour hc)
    exact ⟨s,sub.cons _,eq⟩

omit [DecidableEq V] in
/-- Independent four-step adjustments on an actual simple path. -/
theorem AdjustableChain.four_step_paths {u v : V} {C : Finset V} {base : ℕ} {d : List ℕ}
    (chain : AdjustableChain G u v C base d) (q : ℕ)
    (cap : q ≤ d.count 1 / 4 + d.count 2 / 2 + d.count 4) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = base+4*q ∧ ∀ x ∈ p.support, x ∈ C := by
  let a := min q (d.count 1 / 4)
  let b := min (q-a) (d.count 2 / 2)
  let c := q-a-b
  have limits : 4*a ≤ d.count 1 ∧ 2*b ≤ d.count 2 ∧ c ≤ d.count 4 := by
    dsimp [c,b,a]; omega
  obtain ⟨s,sub,len⟩ := select_steps d (4*a) (2*b) c limits.1 limits.2.1 limits.2.2
  obtain ⟨p,hp,size,onC⟩ := chain s sub
  refine ⟨p,hp,?_,onC⟩
  dsimp [c,b,a] at len
  omega

/-- Grouping switches into fours discards at most five units of span.
The number of switches also bounds the usable span from below. -/
theorem grouped_span (d : List ℕ) (allowed : ∀ x ∈ d, x = 1 ∨ x = 2 ∨ x = 4) :
    let width := 4*(d.count 1 / 4 + d.count 2 / 2 + d.count 4)
    width ≤ d.sum ∧ d.sum ≤ width+5 ∧ d.length ≤ width+4 := by
  have totals : d.sum = d.count 1 + 2*d.count 2 + 4*d.count 4 ∧
      d.length = d.count 1 + d.count 2 + d.count 4 := by
    induction d with
    | nil => simp
    | cons x t ih =>
      obtain ⟨s,n⟩ := ih (fun x hx => allowed x (List.mem_cons_of_mem _ hx))
      rcases allowed x (List.mem_cons_self ..) with rfl|rfl|rfl <;> simp [s,n] <;> omega
  dsimp
  omega

end Erdos64.FixedOrdinaryGirth
