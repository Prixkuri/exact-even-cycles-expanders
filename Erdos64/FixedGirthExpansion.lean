import Erdos64.FixedOrdinaryGirth

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Original edge identities whose endpoints both belong to S. -/
noncomputable def insideEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  G.edgeFinset ∩ S.sym2

/-- Edges of H meeting S and its relative complement. -/
noncomputable def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (H S : Finset V) :=
  insideEdges G H \ (insideEdges G S ∪ insideEdges G (H \ S))

theorem inside_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (insideEdges G S).card = (G.induce (S : Set V)).edgeFinset.card := by
  classical
  have eq := (congrArg Finset.card (G.map_edgeFinset_induce (s := (S : Set V)))).symm
  rw [Finset.card_map] at eq
  have ss : @Set.toFinset V (S : Set V) (Subtype.fintype (Membership.mem (S : Set V))) = S := by
    ext v
    simp only [Set.mem_toFinset,Finset.mem_coe]
  rw [ss] at eq
  apply eq.trans
  congr 1
  ext e
  simp only [mem_edgeFinset]

private theorem inside_mono (G : SimpleGraph V) [DecidableRel G.Adj] {S H : Finset V} (h : S ⊆ H) :
    insideEdges G S ⊆ insideEdges G H := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ⟨edge,pair⟩ := Finset.mem_inter.mp he
    have ⟨ha,hb⟩ := Finset.mk_mem_sym2_iff.mp pair
    exact Finset.mem_inter.mpr ⟨edge,Finset.mk_mem_sym2_iff.mpr ⟨h ha,h hb⟩⟩

theorem cut_partition (G : SimpleGraph V) [DecidableRel G.Adj] {S H : Finset V} (h : S ⊆ H) :
    (cutEdges G H S).card + (insideEdges G S).card + (insideEdges G (H \ S)).card =
      (insideEdges G H).card := by
  classical
  have dis : Disjoint (insideEdges G S) (insideEdges G (H \ S)) := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro hs hc
      have ab := Finset.mk_mem_sym2_iff.mp (Finset.mem_inter.mp hs).2
      have other := Finset.mk_mem_sym2_iff.mp (Finset.mem_inter.mp hc).2
      exact (Finset.mem_sdiff.mp other.1).2 ab.1
  have sub := Finset.union_subset (inside_mono G h) (inside_mono G (Finset.sdiff_subset : H \ S ⊆ H))
  have size := Finset.card_le_card sub
  rw [cutEdges,Finset.card_sdiff_of_subset sub,Finset.card_union_of_disjoint dis] 
  rw [Finset.card_union_of_disjoint dis] at size
  omega

/-- Maximization in Section 4.5, part I. A single maximizing induced set
satisfies the incidence bound and the edge-cut bound simultaneously for every subset. -/
theorem exists_density_maximizer_within (G : SimpleGraph V) [DecidableRel G.Adj]
    (domain : Finset V) (inh : domain.Nonempty) (φ : ℕ → ℝ) (mono : MonotoneOn φ (Set.Ici 1)) (pos : ∀ k, 0 < k → 0 < φ k) :
    ∃ (H : Finset V) (q : ℝ), H ⊆ domain ∧ H.Nonempty ∧ 0 ≤ q ∧
      ((insideEdges G H).card : ℝ) = q * H.card * φ H.card ∧
      (∀ Y ⊆ domain, ((insideEdges G Y).card : ℝ) ≤ q * Y.card * φ Y.card) ∧
      ∀ S ⊆ H,
        q * S.card * φ H.card ≤ ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card ∧
        q * S.card * (φ H.card - φ S.card) ≤ (cutEdges G H S).card := by
  classical
  let options := domain.powerset.filter (fun s : Finset V => s.Nonempty)
  let score (s : Finset V) := ((insideEdges G s).card : ℝ) / (s.card * φ s.card)
  have available : domain ∈ options := by simp [options,inh]
  obtain ⟨H,hH,best⟩ := options.exists_max_image score ⟨_,available⟩
  have hn := (Finset.mem_filter.mp hH).2
  have within := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
  let q := score H
  have denominator (s : Finset V) (non : s.Nonempty) : 0 < (s.card : ℝ) * φ s.card :=
    mul_pos (by exact_mod_cast Finset.card_pos.mpr non) (pos _ (Finset.card_pos.mpr non))
  have eq : ((insideEdges G H).card : ℝ) = q * H.card * φ H.card := by
    unfold q score
    rw [mul_assoc,div_mul_cancel₀ _ (denominator H hn).ne']
  have nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (denominator H hn).le
  have bound (Y : Finset V) (hy : Y ⊆ domain) : ((insideEdges G Y).card : ℝ) ≤ q * Y.card * φ Y.card := by
    by_cases non : Y.Nonempty
    · rw [mul_assoc]
      exact (div_le_iff₀ (denominator Y non)).mp (best Y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hy,non⟩))
    · simp [Finset.not_nonempty_iff_eq_empty.mp non,insideEdges]
  refine ⟨H,q,within,hn,nonneg,eq,bound,?_⟩
  intro S sub
  let R := H \ S
  have hrsub : R ⊆ domain := Finset.sdiff_subset.trans within
  have size : (R.card : ℝ) + S.card = H.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have weakened : ((insideEdges G R).card : ℝ) ≤ q * R.card * φ H.card := by
    by_cases hr : R.Nonempty
    · exact (bound R hrsub).trans (mul_le_mul_of_nonneg_left (mono (Finset.card_pos.mpr hr)
        (Finset.card_pos.mpr hn) (Finset.card_le_card Finset.sdiff_subset)) (by positivity))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hr] using bound R hrsub
  have inc : q * S.card * φ H.card ≤ ((insideEdges G H).card : ℝ) - (insideEdges G R).card := by
    rw [eq,← size]
    nlinarith
  refine ⟨inc,?_⟩
  have partition : ((cutEdges G H S).card : ℝ) + (insideEdges G S).card + (insideEdges G R).card =
      (insideEdges G H).card := by exact_mod_cast cut_partition G sub
  nlinarith [bound S (sub.trans within)]

theorem exists_density_maximizer [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℕ → ℝ) (mono : MonotoneOn φ (Set.Ici 1)) (pos : ∀ k, 0 < k → 0 < φ k) :
    ∃ (H : Finset V) (q : ℝ), H.Nonempty ∧ 0 ≤ q ∧
      ((insideEdges G H).card : ℝ) = q * H.card * φ H.card ∧
      (∀ Y : Finset V, ((insideEdges G Y).card : ℝ) ≤ q * Y.card * φ Y.card) ∧
      ∀ S ⊆ H,
        q * S.card * φ H.card ≤ ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card ∧
        q * S.card * (φ H.card - φ S.card) ≤ (cutEdges G H S).card := by
  obtain ⟨H,q,_,hn,hq,eq,bound,cuts⟩ :=
    exists_density_maximizer_within G Finset.univ Finset.univ_nonempty φ mono pos
  exact ⟨H,q,hn,hq,eq,fun Y => bound Y (Finset.subset_univ _),cuts⟩
noncomputable def outsideNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (H S : Finset V) : Finset V :=
  (H \ S).filter fun y => ∃ x ∈ S, G.Adj x y

/-- Every cut edge is charged to its end outside S. -/
theorem cut_le_outside_degree (G : SimpleGraph V) [DecidableRel G.Adj] (H S : Finset V)
    (b : ℕ) (degree : ∀ v ∈ H, G.degree v ≤ b) :
    (cutEdges G H S).card ≤ (outsideNeighbors G H S).card * b := by
  classical
  let N := outsideNeighbors G H S
  have sub : cutEdges G H S ⊆ N.biUnion (fun v => G.incidenceFinset v) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨kept,off⟩ := Finset.mem_sdiff.mp he
      obtain ⟨edge,inside⟩ := Finset.mem_inter.mp kept
      have adj := G.mem_edgeFinset.mp edge
      obtain ⟨hx,hy⟩ := Finset.mk_mem_sym2_iff.mp inside
      by_cases xs : x ∈ S <;> by_cases ys : y ∈ S
      · exact False.elim (off (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨edge,Finset.mk_mem_sym2_iff.mpr ⟨xs,ys⟩⟩)))
      · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy,ys⟩,x,xs,adj⟩,
          (G.mem_incidenceFinset _ _).mpr ⟨adj,Sym2.mem_mk_right ..⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,xs⟩,y,ys,adj.symm⟩,
          (G.mem_incidenceFinset _ _).mpr ⟨adj,Sym2.mem_mk_left ..⟩⟩
      · exact False.elim (off (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨edge,Finset.mk_mem_sym2_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hx,xs⟩,Finset.mem_sdiff.mpr ⟨hy,ys⟩⟩⟩)))
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ v ∈ N, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ N, b := Finset.sum_le_sum (fun v hv => by
      rw [card_incidenceFinset_eq_degree]; exact degree v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1)
    _ = _ := by simp [N]

/-- The paper uses base-two logarithms and the constant 0.01. -/
noncomputable def scale (k : ℕ) : ℝ := Real.logb 2 (2*k)
noncomputable def potential (k : ℕ) : ℝ := 1 - (1/100 : ℝ) / scale k

theorem scale_one_le {k : ℕ} (hk : 1 ≤ k) : 1 ≤ scale k := by
  calc
    (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by
      have kl : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith)

theorem potential_pos {k : ℕ} (hk : 0 < k) : 0 < potential k := by
  have h := scale_one_le hk
  unfold potential
  have z : 0 < scale k := by linarith
  rw [sub_pos,div_lt_iff₀ z]
  linarith

theorem potential_monotone : MonotoneOn potential (Set.Ici 1) := by
  intro x hx y hy le
  have pos := scale_one_le hx
  have order : scale x ≤ scale y := Real.logb_le_logb_of_le (by norm_num) (by
    have : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x from hx)
    positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 le)
  unfold potential
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by linarith) order) _

/-- The loss in potential between k and m is uniformly at least
0.01 / log₂(2m)² when 2k ≤ m. -/
theorem potential_gap {k m : ℕ} (hk : 0 < k) (half : 2*k ≤ m) :
    (1/100 : ℝ) / (scale m)^2 ≤ potential m - potential k := by
  have ka := scale_one_le hk
  have hpos : 0 < (2*(k:ℝ)) := by positivity
  have step : 1 + scale k ≤ scale m := by
    calc
      _ = Real.logb 2 (2*(2*(k:ℝ))) := by rw [Real.logb_mul (by norm_num) hpos.ne',Real.logb_self_eq_one (by norm_num),scale]
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 half)
  have hp : 0 < scale k := by linarith
  have hm : 0 < scale m := by linarith
  unfold potential
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ scale m - scale k - 1 by linarith) hm.le]

/-- Uniform expansion from the maximizing set. The constants are written
without big-O: q is at least 1.49, the incident-edge density exceeds 1.4,
and all sets of at most half the order have the logarithmic cut bound. -/
theorem expanding_induced_set [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) (deg : ∀ v, G.degree v ≤ b)
    (dense : 149 * Fintype.card V ≤ 100 * G.edgeFinset.card) :
    ∃ (H : Finset V) (q : ℝ), H.Nonempty ∧ (149/100 : ℝ) ≤ q ∧
      (7/5 : ℝ) < q * potential H.card ∧
      (∀ S ⊆ H, q * S.card * potential H.card ≤
        ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) ∧
      ∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
        q * S.card * ((1/100 : ℝ) / (scale H.card)^2) ≤
          ((outsideNeighbors G H S).card : ℝ) * b := by
  classical
  obtain ⟨H,q,hn,qn,_,maximal,cuts⟩ :=
    exists_density_maximizer G potential potential_monotone (fun _ h => potential_pos h)
  have pot (k : ℕ) (hk : 0 < k) : (99/100 : ℝ) ≤ potential k ∧ potential k ≤ 1 := by
    have sk := scale_one_le hk
    have sp : 0 < scale k := by linarith
    unfold potential
    constructor
    · have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num : (0:ℝ) < 1) sk
      linarith
    · have := div_nonneg (by norm_num : (0:ℝ) ≤ 1/100) sp.le
      linarith
  let n := Fintype.card V
  have np : 0 < n := Fintype.card_pos
  have allEdges : insideEdges G Finset.univ = G.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v w => simp [insideEdges,Finset.mk_mem_sym2_iff]
  have all := maximal Finset.univ
  rw [allEdges,Finset.card_univ] at all
  have dom := mul_le_mul_of_nonneg_left (pot n np).2 (mul_nonneg qn (Nat.cast_nonneg n))
  have compare : ((G.edgeFinset.card : ℕ) : ℝ) ≤ q * n := all.trans (by simpa [n] using dom)
  have mass : (149:ℝ) * n ≤ 100 * G.edgeFinset.card := by exact_mod_cast dense
  have lb : (149/100 : ℝ) ≤ q := by
    by_contra! h
    have bad := mul_lt_mul_of_pos_right h (show (0:ℝ) < n by exact_mod_cast np)
    linarith
  have density := mul_le_mul lb (pot H.card (Finset.card_pos.mpr hn)).1 (by norm_num) qn
  refine ⟨H,q,hn,lb,by linarith,fun S sub => (cuts S sub).1,?_⟩
  intro S sub sn half
  have lower := mul_le_mul_of_nonneg_left (potential_gap (Finset.card_pos.mpr sn) half)
    (mul_nonneg qn (Nat.cast_nonneg S.card))
  apply lower.trans ((cuts S sub).2.trans ?_)
  exact_mod_cast cut_le_outside_degree G H S b (fun v _ => deg v)

/-- Choose a smallest qualifying induced vertex set. Failure on every
smaller nonempty subset is precisely inequality (1) in the paper. -/
theorem minimal_relaxed_density [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : ℝ) (dense : a * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    let threshold := fun k : ℕ => a - (1/100 : ℝ) / Real.sqrt (scale k)
    ∃ Y : Finset V, Y.Nonempty ∧ threshold Y.card * Y.card ≤ 2 * (insideEdges G Y).card ∧
      ∀ T ⊂ Y, T.Nonempty → 2 * ((insideEdges G T).card : ℝ) < threshold T.card * T.card := by
  classical
  intro threshold
  let good (Y : Finset V) := Y.Nonempty ∧ threshold Y.card * Y.card ≤ 2 * (insideEdges G Y).card
  let opts := Finset.univ.filter good
  have full : insideEdges G Finset.univ = G.edgeFinset := by ext e; induction e using Sym2.inductionOn; simp [insideEdges]
  have start : Finset.univ ∈ opts := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.univ_nonempty,?_⟩
    rw [full,Finset.card_univ]
    apply le_trans _ dense
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sub_le_self _ (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  obtain ⟨Y,hY,minimum⟩ := opts.exists_min_image Finset.card ⟨_,start⟩
  have hy : good Y := (Finset.mem_filter.mp hY).2
  refine ⟨Y,hy.1,hy.2,?_⟩
  intro T lt ne
  by_contra! large
  have yes : T ∈ opts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,large⟩
  exact (Finset.card_lt_card lt).not_ge (minimum T yes)

/-- Small-set expansion at finite scales: the slack in the local density
threshold pays for the loss in the ambient incidence bound. -/
theorem small_set_expansion (G : SimpleGraph V) [DecidableRel G.Adj] {H S : Finset V}
    (sub : S ⊆ H) (non : S.Nonempty) (b : ℕ) (deg : ∀ v ∈ H, G.degree v ≤ b)
    (a err : ℝ)
    (inc : (a/2 - err) * S.card ≤ ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card)
    (localBound : 2 * ((insideEdges G S).card : ℝ) <
      (a - (1/100 : ℝ) / Real.sqrt (scale S.card)) * S.card)
    (margin : err * Real.sqrt (scale S.card) ≤ 3/1000) :
    (2/1000 : ℝ) / Real.sqrt (scale S.card) * S.card <
      ((outsideNeighbors G H S).card : ℝ) * b := by
  have pos := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (scale_one_le (Finset.card_pos.mpr non)))
  have loss := (le_div_iff₀ pos).mpr margin
  have mulLoss := mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg S.card)
  have identity : (1/100 : ℝ) / Real.sqrt (scale S.card) =
      2 * ((2/1000 : ℝ) / Real.sqrt (scale S.card) + (3/1000 : ℝ) / Real.sqrt (scale S.card)) := by ring
  have part : ((cutEdges G H S).card : ℝ) + (insideEdges G S).card + (insideEdges G (H \ S)).card =
      (insideEdges G H).card := by exact_mod_cast cut_partition G sub
  have upper : ((cutEdges G H S).card : ℝ) ≤ ((outsideNeighbors G H S).card : ℝ) * b := by
    exact_mod_cast cut_le_outside_degree G H S b deg
  rw [identity] at localBound
  nlinarith

end Erdos64.FixedOrdinaryGirth
