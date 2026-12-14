import Erdos64.FixedGirthMarkedExits

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local handshake identity: subtracting edges wholly outside S
counts internal edges once; summing degrees counts them twice. -/
theorem local_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ v ∈ S, G.degree v) + (insideEdges G (Finset.univ \ S)).card =
      G.edgeFinset.card + (insideEdges G S).card := by
  classical
  have atVertex (v : V) : G.degree v = ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0 : ℕ) := by
    rw [← G.card_incidenceFinset_eq_degree,Finset.sum_boole]
    congr 1
    ext e
    simp [G.mem_incidenceFinset]; rfl
  have count (U : Finset V) : (insideEdges G U).card =
      ∑ e ∈ G.edgeFinset, (if e ∈ U.sym2 then 1 else 0 : ℕ) := by
    rw [Finset.sum_boole]
    congr 1

  simp_rw [atVertex]
  rw [Finset.sum_comm,count,count,← Finset.sum_add_distrib]
  conv_rhs => lhs; rw [Finset.card_eq_sum_ones]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have ne := (show G.Adj x y from G.mem_edgeFinset.mp he).ne
    rw [Finset.sum_boole]
    have eq : S.filter (fun v => v ∈ s(x,y)) = ({x,y} : Finset V).filter (· ∈ S) := by
      ext a
      simp [Sym2.mem_iff,and_comm,eq_comm]
    rw [eq,Finset.filter_insert,Finset.filter_singleton]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [hx,hy,ne]

/-- At least 49 percent of a cyclic vertex set is marked whenever
the incident-edge bound has coefficient 1.49 and the set spans at
least as many edges as vertices. -/
theorem subcubic_marks_dense (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (cap : ∀ v ∈ S, G.degree v ≤ 3)
    (edges : S.card ≤ (insideEdges G S).card)
    (inc : 149*S.card + 100*(insideEdges G (Finset.univ \ S)).card ≤ 100*G.edgeFinset.card) :
    49*S.card ≤ 100*(S.filter (fun v => 3 ≤ G.degree v)).card := by
  have upper : ∑ v ∈ S, G.degree v ≤ 2*S.card+(S.filter (fun v => 3 ≤ G.degree v)).card := by
    calc
      _ ≤ ∑ v ∈ S, (2 + if 3 ≤ G.degree v then 1 else 0 : ℕ) := by
        apply Finset.sum_le_sum
        intro v hv
        have := cap v hv
        split <;> omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_boole]; simp [Nat.mul_comm]
  have := local_degree_sum G S
  omega

/-- A triple forming a two-edge path cannot consist entirely of
unmarked vertices when it touches strictly more than four edges. -/
theorem subcubic_triple_mark (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c)
    (inc : (insideEdges G (Finset.univ \ {a,b,c})).card + 4 < G.edgeFinset.card) :
    3 ≤ G.degree a ∨ 3 ≤ G.degree b ∨ 3 ≤ G.degree c := by
  classical
  let S : Finset V := {a,b,c}
  have ne : s(a,b) ≠ s(b,c) := by simp [ab.ne,ac]
  have sub : ({s(a,b),s(b,c)} : Finset (Sym2 V)) ⊆ insideEdges G S := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr ab,Finset.mk_mem_sym2_iff.mpr (by simp [S])⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr bc,Finset.mk_mem_sym2_iff.mpr (by simp [S])⟩
  have lower := Finset.card_le_card sub
  simp [ne] at lower
  have count := local_degree_sum G S
  have total : (∑ v ∈ S, G.degree v) = G.degree a+G.degree b+G.degree c := by simp [S,ab.ne,bc.ne,ac,Nat.add_assoc]
  rw [total] at count
  change (insideEdges G (Finset.univ \ S)).card + 4 < _ at inc
  omega

/-- Case A on an actual (possibly nonspanning) simple cycle in the
ambient subcubic graph. The common incidence hypothesis supplies both
the density and the consecutive-position condition for the exits. -/
theorem degree_marks_of_subcubic_incidence (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (c : G.Walk u u) [NeZero c.length] (hc : c.IsCycle) (long : 6 ≤ c.length)
    (cap : ∀ v, G.degree v ≤ 3)
    (inc : ∀ S : Finset V, 149*S.card+100*(insideEdges G (Finset.univ \ S)).card ≤
      100*G.edgeFinset.card) :
    ∃ B : Finset (ZMod c.length), (∀ x ∈ B, 3 ≤ G.degree (c.getVert x.val)) ∧
      49*c.length ≤ 100*B.card ∧ ∀ x : ZMod c.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B := by
  classical
  let f (x : ZMod c.length) := c.getVert x.val
  have inj : Function.Injective f := by
    intro x y eq
    apply ZMod.val_injective
    exact hc.getVert_injOn' (by have := ZMod.val_lt x; change x.val ≤ c.length-1; omega)
      (by have := ZMod.val_lt y; change y.val ≤ c.length-1; omega) eq
  let S := Finset.univ.image f
  have size : S.card = c.length := by simp [S,Finset.card_image_of_injective _ inj,ZMod.card]
  have support (v) (hv : v ∈ c.support) : v ∈ S := by
    obtain ⟨i,iv,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases lt : i < c.length
    · exact Finset.mem_image.mpr ⟨(i : ZMod c.length),Finset.mem_univ _,by simpa [f,ZMod.val_natCast_of_lt lt] using iv⟩
    · have last : i = c.length := by omega
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simpa [f,last] using iv⟩
  have incl : c.edges.toFinset ⊆ insideEdges G S := by
    intro e he
    have edge := List.mem_toFinset.mp he
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr (c.edges_subset_edgeSet edge),
        Finset.mk_mem_sym2_iff.mpr ⟨support _ (c.fst_mem_support_of_mem_edges edge),
          support _ (c.snd_mem_support_of_mem_edges edge)⟩⟩
  have edges : S.card ≤ (insideEdges G S).card := by
    simpa [size,List.toFinset_card_of_nodup hc.isTrail.edges_nodup] using Finset.card_le_card incl
  let B := Finset.univ.filter (fun x : ZMod c.length => 3 ≤ G.degree (f x))
  have density := subcubic_marks_dense G S (fun v _ => cap v) edges (inc S)
  have same : S.filter (fun v => 3 ≤ G.degree v) = B.image f := by
    ext v
    simp [S,B]
    aesop
  rw [size,same,Finset.card_image_of_injective B inj] at density
  refine ⟨B,fun x hx => (Finset.mem_filter.mp hx).2,density,?_⟩
  have adj (x : ZMod c.length) : G.Adj (f x) (f (x+1)) := by
    have val : (x+1).val = (x.val+1)%c.length := by
      rw [← Nat.cast_one (R := ZMod c.length),← ZMod.natCast_zmod_val x,← Nat.cast_add,ZMod.val_natCast]
      simp
    have e := c.adj_getVert_succ (ZMod.val_lt x)
    dsimp [f]
    rw [val]
    by_cases h : x.val+1 < c.length
    · rwa [Nat.mod_eq_of_lt h]
    · have last : x.val+1 = c.length := by have := ZMod.val_lt x; omega
      simpa [last] using e
  intro x
  have ac : f x ≠ f (x+1+1) := by
    intro eq
    have zero : (2 : ZMod c.length) = 0 := by linear_combination -(inj eq)
    have val := congrArg ZMod.val zero
    rw [ZMod.val_ofNat,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at val
    omega
  have ab := adj x
  have bc := adj (x+1)
  have cost := inc {f x,f (x+1),f (x+1+1)}
  rw [Finset.card_insert_of_notMem (by simp [ab.ne,ac]),Finset.card_insert_of_notMem (by simp [bc.ne]),
    Finset.card_singleton] at cost
  have choice := subcubic_triple_mark G ab bc ac (by omega)
  rw [show x+1+1 = x+2 by ring] at choice
  simpa [B] using choice

/-- Transfer the incidence inequality on subsets of H to the graph
induced on H, keeping the original edge identities through the embedding. -/
theorem induced_incidence_bound (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (inc : ∀ S ⊆ H, (149/100 : ℝ)*S.card ≤
      ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) :
    let J := G.induce (H : Set V)
    ∀ S : Finset ↥H, 149*S.card+100*(insideEdges J (Finset.univ \ S)).card ≤
      100*J.edgeFinset.card := by
  classical
  intro J S
  let U := S.image Subtype.val
  have sub : U ⊆ H := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have sz : U.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have bound := inc U sub
  rw [sz,inside_card G H] at bound
  let i := Sym2.map (Subtype.val : ↥H → V)
  have inj : Function.Injective i := Sym2.map.injective Subtype.val_injective
  have incl : (insideEdges J (Finset.univ \ S)).image i ⊆ insideEdges G (H \ U) := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    induction z using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨adj,xy⟩ := Finset.mem_inter.mp hz
      obtain ⟨xx,yy⟩ := Finset.mk_mem_sym2_iff.mp xy
      have out (a : ↥H) (ha : a ∈ Finset.univ \ S) : a.val ∈ H \ U := by
        refine Finset.mem_sdiff.mpr ⟨a.property,?_⟩
        intro mem
        obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp mem
        exact (Finset.mem_sdiff.mp ha).2 (Subtype.ext eq ▸ hv)
      exact Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr (J.mem_edgeFinset.mp adj),
        Finset.mk_mem_sym2_iff.mpr ⟨out x xx,out y yy⟩⟩
  have cnt := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ inj] at cnt
  change _ ≤ 100*J.edgeFinset.card
  change _ ≤ (J.edgeFinset.card : ℝ) - _ at bound
  exact_mod_cast (show (149:ℝ)*S.card+100*(insideEdges J (Finset.univ \ S)).card ≤
    100*J.edgeFinset.card by linarith [show ((insideEdges J (Finset.univ \ S)).card : ℝ) ≤
      (insideEdges G (H \ U)).card by exact_mod_cast cnt])

/-- Extract the Section V ambient graph in case A. Both expansion
estimates and the marked-exit conditions for every long cycle hold for
this single choice of H. -/
theorem subcubic_expansion_with_cycle_marks :
    ∃ g : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V],
      g ≤ G.girth → (∀ x, G.degree x ≤ 3) →
      299*Fintype.card V ≤ 200*G.edgeFinset.card →
      ∃ H : Finset V, H.Nonempty ∧ G.girth ≤ H.card ∧
        (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
          (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*3) ∧
        (∀ S ⊆ H, S.Nonempty → S.card ≤ ⌈Real.exp ((Real.logb 2 (scale H.card))^8)⌉₊ →
          (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card < ((outsideNeighbors G H S).card : ℝ)*3) ∧
        let J := G.induce (H : Set V)
        ∀ {u : ↥H} (c : J.Walk u u) [NeZero c.length], c.IsCycle → 6 ≤ c.length →
          ∃ B : Finset (ZMod c.length), (∀ x ∈ B, 3 ≤ J.degree (c.getVert x.val)) ∧
            49*c.length ≤ 100*B.card ∧ ∀ x : ZMod c.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B := by
  classical
  obtain ⟨g,extract⟩ := expansion_with_fixed_incidence (299/100) (149/100)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨g,?_⟩
  intro G _ _ girth cap dense
  have avg : (299/100 : ℝ)*Fintype.card V ≤ 2*G.edgeFinset.card := by
    have bound : 299*(Fintype.card V : ℝ) ≤ 200*(G.edgeFinset.card : ℝ) := by exact_mod_cast dense
    linarith
  obtain ⟨H,non,order,inc,large,small⟩ := extract V G 3 girth cap avg
  refine ⟨H,non,order,large,small,?_⟩
  intro J u c _ cycle long
  have degrees (x : ↥H) : J.degree x ≤ 3 := by
    let e := Embedding.induce (G := G) (H : Set V)
    let f (w : J.neighborSet x) : G.neighborSet x.val := ⟨w.val.val,w.property⟩
    have card := Fintype.card_le_of_injective f (fun _ _ eq => Subtype.ext
      (Subtype.ext (congrArg (fun y : G.neighborSet x.val => y.val) eq)))
    simp only [card_neighborSet_eq_degree] at card
    exact card.trans (cap x.val)
  exact degree_marks_of_subcubic_incidence J c cycle long degrees (induced_incidence_bound G H inc)

end Erdos64.FixedOrdinaryGirth
