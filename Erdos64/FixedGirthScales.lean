import Erdos64.FixedGirthExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph Filter
open scoped Classical Topology
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem scale_mono {m n : ℕ} (hm : 0 < m) (mn : m ≤ n) : scale m ≤ scale n :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 mn)

/-- In the relaxed minimal graph, comparison with the whole vertex set
costs at most 0.03 / sqrt(log₂(2m)) in the density of the maximizing set. -/
theorem maximizer_density_error {m n : ℕ} {a q : ℝ} (hm : 0 < m) (mn : m ≤ n)
    (acap : a ≤ 5) (qn : 0 ≤ q)
    (compare : a - (1/100 : ℝ)/Real.sqrt (scale n) ≤ 2*q*potential n) :
    a/2 - (3/100 : ℝ)/Real.sqrt (scale m) ≤ q * potential m := by
  have sm := scale_one_le hm
  have rm : 1 ≤ Real.sqrt (scale m) := by simpa using Real.sqrt_le_sqrt sm
  have pos : 0 < Real.sqrt (scale m) := by linarith
  have order := Real.sqrt_le_sqrt (scale_mono hm mn)
  have loss := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/100) pos order
  have np := scale_one_le (hm.trans_le mn)
  have up : potential n ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  have qlow : a/2 - (1/200 : ℝ)/Real.sqrt (scale m) ≤ q := by
    have bound := mul_le_mul_of_nonneg_left up (show 0 ≤ 2*q by positivity)
    linarith [show (1/100 : ℝ)/Real.sqrt (scale m) = 2*((1/200 : ℝ)/Real.sqrt (scale m)) by ring]
  have rsmall : Real.sqrt (scale m) ≤ scale m := by
    nlinarith [Real.sq_sqrt (show 0 ≤ scale m by linarith),mul_nonneg (sub_nonneg.mpr rm) pos.le]
  have frac := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/100) pos rsmall
  have term := mul_le_mul_of_nonneg_right qlow (potential_pos hm).le
  have cost := mul_le_mul_of_nonneg_right (show a/2 ≤ 5/2 by linarith)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 1/100) (show 0 ≤ scale m by linarith))
  have cross := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 1/200) pos.le)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 1/100) (show 0 ≤ scale m by linarith))
  unfold potential at term ⊢
  nlinarith [show (3/100 : ℝ)/Real.sqrt (scale m) =
    (1/200 : ℝ)/Real.sqrt (scale m) + (5/2)*((1/100 : ℝ)/Real.sqrt (scale m)) by ring]

/-- The paper's T = ceil(exp((log₂ s)^8)) fits the finite small-set margin
for every sufficiently large s. The ceiling is included. -/
theorem eventual_small_scale : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ k : ℕ,
    0 < k → k ≤ ⌈Real.exp ((Real.logb 2 s)^8)⌉₊ → 100 * scale k ≤ s := by
  have logpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let c := (Real.log 2)^9/200
  have cp : 0 < c := by dsimp [c]; positivity
  have h := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 1)).bound cp
  obtain ⟨s₀,large⟩ := eventually_atTop.1 h
  refine ⟨max s₀ 400,?_⟩
  intro s hs k hk small
  have hs₀ := (le_max_left s₀ 400).trans hs
  have big := (le_max_right s₀ 400).trans hs
  have sp : 0 < s := by linarith
  have poly := large s hs₀
  simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs] at poly
  have poly' : (Real.log s)^8 ≤ c*s := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ (Real.log s)^8),abs_of_pos sp] using poly
  let t := (Real.logb 2 s)^8
  have posT : 0 ≤ t := by dsimp [t]; positivity
  have expOne := Real.one_le_exp posT
  have kc : (k:ℝ) ≤ 2*Real.exp t := by
    have h1 : (k:ℝ) ≤ (⌈Real.exp t⌉₊ : ℕ) := by exact_mod_cast small
    have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have logbound : scale k ≤ Real.logb 2 (4*Real.exp t) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have four : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.logb_mul (by norm_num) (by norm_num),Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by norm_num) (Real.exp_pos t).ne',four,Real.logb,Real.log_exp] at logbound
  have ratio : t / Real.log 2 ≤ s/200 := by
    dsimp [t,Real.logb]
    rw [div_pow]
    apply (div_le_iff₀ logpos).mpr
    apply (div_le_iff₀ (pow_pos logpos _)).mpr
    dsimp [c] at poly'
    linarith only [poly',show (Real.log 2)^9/200*s = s/200*Real.log 2*(Real.log 2)^8 by ring]
  linarith

/-- A single induced vertex set in the original graph satisfies both
regimes of (3). The threshold in log₂(2m) is absolute and precedes the
choice of graph. The result applies to all three density cases of §4.5. -/
theorem two_scale_expanding_set_with_error :
    ∃ s₀ : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) (a : ℝ),
      (∀ v, G.degree v ≤ b) → 299/100 ≤ a → a ≤ 5 →
      a * Fintype.card V ≤ 2 * G.edgeFinset.card →
      ∃ H : Finset V, H.Nonempty ∧
        (∀ S ⊆ H, (a/2 - (3/100 : ℝ)/Real.sqrt (scale H.card))*S.card ≤
          ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) ∧
        (∀ S ⊆ H, (7/5 : ℝ) * S.card ≤
          ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) ∧
        (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
          (1/100 : ℝ) / (scale H.card)^2 * S.card ≤ ((outsideNeighbors G H S).card : ℝ) * b) ∧
        (s₀ ≤ scale H.card → ∀ S ⊆ H, S.Nonempty →
          S.card ≤ ⌈Real.exp ((Real.logb 2 (scale H.card))^8)⌉₊ →
          (2/1000 : ℝ) / Real.sqrt (scale S.card) * S.card < ((outsideNeighbors G H S).card : ℝ) * b) := by
  classical
  obtain ⟨s₀,threshold⟩ := eventual_small_scale
  refine ⟨s₀,?_⟩
  intro V _ _ _ G _ b a degrees amin acap dense
  obtain ⟨Y,yn,yd,proper⟩ := minimal_relaxed_density G a dense
  obtain ⟨H,q,within,hn,qn,_,maximal,cuts⟩ := exists_density_maximizer_within G Y yn
    potential potential_monotone (fun _ h => potential_pos h)
  have yp : (0:ℝ) < Y.card := by exact_mod_cast Finset.card_pos.mpr yn
  have sh := scale_one_le (Finset.card_pos.mpr hn)
  have sy := scale_one_le (Finset.card_pos.mpr yn)
  have compare : a - (1/100 : ℝ)/Real.sqrt (scale Y.card) ≤ 2*q*potential Y.card := by
    apply le_of_mul_le_mul_right _ yp
    have bound := maximal Y (Finset.Subset.refl _)
    dsimp only at yd
    nlinarith
  have err := maximizer_density_error (Finset.card_pos.mpr hn) (Finset.card_le_card within) acap qn compare
  have root : 1 ≤ Real.sqrt (scale H.card) := by simpa using Real.sqrt_le_sqrt sh
  have loss := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3/100) (by norm_num : (0:ℝ) < 1) root
  have density : 7/5 ≤ q * potential H.card := by linarith
  have qge : 1 ≤ q := by
    have h : potential H.card ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left h qn]
  refine ⟨H,hn,?_,?_,?_,?_⟩
  · intro S hs
    exact (mul_le_mul_of_nonneg_right err (Nat.cast_nonneg S.card)).trans (by simpa [mul_right_comm] using (cuts S hs).1)
  · intro S sub
    have bound := mul_le_mul_of_nonneg_right density (Nat.cast_nonneg S.card)
    exact (by simpa [mul_right_comm] using bound : (7/5 : ℝ) * S.card ≤ q*S.card*potential H.card).trans (cuts S sub).1
  · intro S sub non half
    have gap := potential_gap (Finset.card_pos.mpr non) half
    have p := mul_le_mul_of_nonneg_left gap (mul_nonneg qn (Nat.cast_nonneg S.card))
    have bnd : ((cutEdges G H S).card : ℝ) ≤ ((outsideNeighbors G H S).card : ℝ) * b := by
      exact_mod_cast cut_le_outside_degree G H S b (fun v _ => degrees v)
    have pos : 0 ≤ (1/100 : ℝ) / (scale H.card)^2 * S.card := by positivity
    have prod := mul_le_mul_of_nonneg_right qge pos
    nlinarith only [p,prod,(cuts S sub).2,bnd]
  · intro large S sub non small
    have ratio := threshold _ large _ (Finset.card_pos.mpr non) small
    have strict : S ⊂ Y := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨sub.trans within,?_⟩
      intro eq
      have eqH : S = H := Finset.Subset.antisymm sub (eq ▸ within)
      rw [eqH] at ratio
      linarith
    apply small_set_expansion G sub non b (fun v _ => degrees v) a ((3/100 : ℝ)/Real.sqrt (scale H.card))
    · have t := mul_le_mul_of_nonneg_right err (Nat.cast_nonneg S.card)
      exact (by simpa [mul_right_comm] using t : _ ≤ q*S.card*potential H.card).trans (cuts S sub).1
    · exact proper S strict non
    · have rsk := Real.sqrt_nonneg (scale S.card)
      have rel : 10*Real.sqrt (scale S.card) ≤ Real.sqrt (scale H.card) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ scale S.card by linarith [scale_one_le (Finset.card_pos.mpr non)]),
          Real.sq_sqrt (show 0 ≤ scale H.card by linarith),sq_nonneg (Real.sqrt (scale H.card) - 10*Real.sqrt (scale S.card))]
      rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < Real.sqrt (scale H.card) by linarith)]
      linarith

theorem two_scale_expanding_set :
    ∃ s₀ : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) (a : ℝ),
      (∀ v, G.degree v ≤ b) → 299/100 ≤ a → a ≤ 5 →
      a * Fintype.card V ≤ 2 * G.edgeFinset.card →
      ∃ H : Finset V, H.Nonempty ∧
        (∀ S ⊆ H, (7/5 : ℝ) * S.card ≤
          ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) ∧
        (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
          (1/100 : ℝ) / (scale H.card)^2 * S.card ≤ ((outsideNeighbors G H S).card : ℝ) * b) ∧
        (s₀ ≤ scale H.card → ∀ S ⊆ H, S.Nonempty →
          S.card ≤ ⌈Real.exp ((Real.logb 2 (scale H.card))^8)⌉₊ →
          (2/1000 : ℝ) / Real.sqrt (scale S.card) * S.card < ((outsideNeighbors G H S).card : ℝ) * b) := by
  obtain ⟨s₀,extract⟩ := two_scale_expanding_set_with_error.{u}
  refine ⟨s₀,?_⟩
  intro V _ _ _ G _ b a cap low high density
  obtain ⟨H,non,_,inc,large,small⟩ := extract V G b a cap low high density
  exact ⟨H,non,inc,large,small⟩

/-- The singleton case of the incidence estimate forces minimum degree two
in H itself, hence the order of H is at least the girth of the original graph. -/
theorem order_ge_girth_of_incidence (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (hn : H.Nonempty) (inc : ∀ S ⊆ H, (7/5 : ℝ)*S.card ≤
      ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) : G.girth ≤ H.card := by
  classical
  let J := G.induce (H : Set V)
  have minimum (v : ↥H) : 2 ≤ J.degree v := by
    let R := H \ {v.val}
    have sub : insideEdges G R ⊆ insideEdges G H := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨edge,pair⟩ := Finset.mem_inter.mp he
        obtain ⟨hx,hy⟩ := Finset.mk_mem_sym2_iff.mp pair
        exact Finset.mem_inter.mpr ⟨edge,Finset.mk_mem_sym2_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩⟩
    have cover : insideEdges G H \ insideEdges G R ⊆
        (J.neighborFinset v).image (fun w => s(v.val,w.val)) := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨inside,off⟩ := Finset.mem_sdiff.mp he
        obtain ⟨edge,pair⟩ := Finset.mem_inter.mp inside
        obtain ⟨hx,hy⟩ := Finset.mk_mem_sym2_iff.mp pair
        have adj := G.mem_edgeFinset.mp edge
        by_cases vx : x = v.val
        · subst x; exact Finset.mem_image.mpr ⟨⟨y,hy⟩,(J.mem_neighborFinset ..).mpr adj,rfl⟩
        by_cases vy : y = v.val
        · subst y; exact Finset.mem_image.mpr ⟨⟨x,hx⟩,(J.mem_neighborFinset ..).mpr adj.symm,Sym2.eq_swap⟩
        exact (off (Finset.mem_inter.mpr ⟨edge,Finset.mk_mem_sym2_iff.mpr
          ⟨by simp [R,hx,vx],by simp [R,hy,vy]⟩⟩)).elim
    have bound := (Finset.card_le_card cover).trans Finset.card_image_le
    rw [Finset.card_sdiff_of_subset sub,card_neighborFinset_eq_degree] at bound
    have lower := inc {v.val} (Finset.singleton_subset_iff.mpr v.property)
    simp only [Finset.card_singleton,Nat.cast_one,mul_one] at lower
    change (7/5 : ℝ) ≤ ((insideEdges G H).card : ℝ) - (insideEdges G R).card at lower
    have two : (insideEdges G R).card + 2 ≤ (insideEdges G H).card := by
      by_contra! small
      have upper : ((insideEdges G H).card : ℝ) ≤ (insideEdges G R).card + 1 := by exact_mod_cast (show _ ≤ _ + 1 by omega)
      linarith
    omega
  letI : Nonempty ↥(H : Set V) := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  obtain ⟨x,p,hp,_⟩ := J.exists_girth_eq_length.mpr (HighEvenGirth.not_acyclic_of_min_two minimum)
  have cycle := hp.map (SimpleGraph.Embedding.induce (G := G) (H : Set V)).injective
    (f := (SimpleGraph.Embedding.induce (G := G) (H : Set V)).toHom)
  have lower := G.girth_le_length cycle
  rw [Walk.length_map] at lower
  have upper := Finset.card_le_univ p.support.tail.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup,List.length_tail,Walk.length_support] at upper
  simpa using lower.trans (by simpa using upper : p.length ≤ Fintype.card ↥H)

/-- Both expansion inequalities of Section 4.5, part I, with an absolute
ordinary-girth threshold. No size prerequisite on the extracted H remains. -/
theorem expansion_of_fixed_girth :
    ∃ g₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) (a : ℝ),
      g₀ ≤ G.girth → (∀ v, G.degree v ≤ b) → 299/100 ≤ a → a ≤ 5 →
      a * Fintype.card V ≤ 2 * G.edgeFinset.card →
      ∃ H : Finset V, H.Nonempty ∧ G.girth ≤ H.card ∧
        (∀ S ⊆ H, (7/5 : ℝ) * S.card ≤
          ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) ∧
        (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
          (1/100 : ℝ) / (scale H.card)^2 * S.card ≤ ((outsideNeighbors G H S).card : ℝ) * b) ∧
        ∀ S ⊆ H, S.Nonempty → S.card ≤ ⌈Real.exp ((Real.logb 2 (scale H.card))^8)⌉₊ →
          (2/1000 : ℝ) / Real.sqrt (scale S.card) * S.card < ((outsideNeighbors G H S).card : ℝ) * b := by
  classical
  obtain ⟨s₀,expand⟩ := two_scale_expanding_set.{u}
  obtain ⟨z,hz⟩ := eventually_atTop.1 ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop s₀)
  obtain ⟨g,hg⟩ := exists_nat_ge z
  refine ⟨g,?_⟩
  intro V _ _ _ G _ b a girth deg amin amax dense
  obtain ⟨H,hn,inc,big,small⟩ := expand V G b a deg amin amax dense
  have order := order_ge_girth_of_incidence G H hn inc
  have lower : (g:ℝ) ≤ H.card := by exact_mod_cast girth.trans order
  exact ⟨H,hn,order,inc,big,small (hz _ (by linarith))⟩

/-- Fixing any incidence coefficient strictly below a/2 costs only a
girth threshold. Both expansion bounds belong to the very same H. -/
theorem expansion_with_fixed_incidence (a t : ℝ) (amin : 299/100 ≤ a)
    (amax : a ≤ 5) (margin : t < a/2) :
    ∃ g₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ),
      g₀ ≤ G.girth → (∀ v, G.degree v ≤ b) → a*Fintype.card V ≤ 2*G.edgeFinset.card →
      ∃ H : Finset V, H.Nonempty ∧ G.girth ≤ H.card ∧
        (∀ S ⊆ H, t*S.card ≤ ((insideEdges G H).card : ℝ) - (insideEdges G (H \ S)).card) ∧
        (∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
          (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b) ∧
        ∀ S ⊆ H, S.Nonempty → S.card ≤ ⌈Real.exp ((Real.logb 2 (scale H.card))^8)⌉₊ →
          (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card < ((outsideNeighbors G H S).card : ℝ)*b := by
  classical
  obtain ⟨s₀,extract⟩ := two_scale_expanding_set_with_error.{u}
  let δ := a/2-t
  have pos : 0 < δ := sub_pos.mpr margin
  let k := (3/100 : ℝ)/δ
  have kp : 0 < k := div_pos (by norm_num) pos
  have grow : Tendsto (fun m : ℕ => scale m) atTop atTop := by
    apply (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  obtain ⟨g,hg⟩ := eventually_atTop.1 (grow.eventually_ge_atTop (max s₀ (k^2)))
  refine ⟨g,?_⟩
  intro V _ _ _ G _ b girth cap density
  obtain ⟨H,non,sharp,weak,large,small⟩ := extract V G b a cap amin amax density
  have order := order_ge_girth_of_incidence G H non weak
  have scaleBound := hg _ (girth.trans order)
  have root : k ≤ Real.sqrt (scale H.card) := by
    simpa [Real.sqrt_sq kp.le] using Real.sqrt_le_sqrt ((le_max_right ..).trans scaleBound)
  have charge : (3/100 : ℝ)/Real.sqrt (scale H.card) ≤ δ := by
    apply (div_le_iff₀ (kp.trans_le root)).mpr
    have prod := (div_le_iff₀ pos).mp root
    linarith
  refine ⟨H,non,order,?_,large,small ((le_max_left ..).trans scaleBound)⟩
  intro S hs
  exact (mul_le_mul_of_nonneg_right (by dsimp [δ] at charge; linarith :
    t ≤ a/2-(3/100 : ℝ)/Real.sqrt (scale H.card)) (Nat.cast_nonneg S.card)).trans (sharp S hs)

/-- Any fixed multiple of the deletion budget exp(C L^8) fits inside
the ambient order for sufficiently large m, where L = log₂(scale m). -/
theorem eventual_deletion_budget (C K : ℝ) (hC : 0 < C) (hK : 0 < K) :
    ∀ᶠ m : ℕ in atTop, K * Real.exp (C * (Real.logb 2 (scale m))^8) ≤ m := by
  let d := Real.log 2
  have hd : 0 < d := Real.log_pos (by norm_num)
  have small := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 1)).bound
    (show 0 < d^9/(2*C) by positivity)
  have growth : Tendsto (fun m : ℕ => scale m) atTop atTop := by
    apply (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [growth.eventually small, growth.eventually_ge_atTop (2*Real.log (2*K)/d),
    growth.eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ)] with m poly overhead sBig mBig
  have sm : 0 < scale m := by linarith
  simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs] at poly
  have polyNat : Real.log (scale m)^8 ≤ d^9/(2*C)*scale m := by
    simpa [abs_of_pos sm,abs_of_nonneg (by positivity : 0 ≤ (Real.log (scale m))^8)] using poly
  have term : C * (Real.logb 2 (scale m))^8 ≤ d * scale m / 2 := by
    rw [Real.logb,div_pow]
    change C * (Real.log (scale m)^8 / d^8) ≤ _
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div] at polyNat
    have est := polyNat
    have est2 := (le_div_iff₀ (by positivity : 0 < 2*C)).mp est
    nlinarith [est2]
  have logMul := (div_le_iff₀ hd).mp overhead
  have eq : scale m * d = Real.log (2*(m:ℝ)) := by
    unfold scale Real.logb d
    exact div_mul_cancel₀ _ hd.ne'
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have cmp : Real.log K + C * (Real.logb 2 (scale m))^8 ≤ Real.log (m:ℝ) := by
    rw [Real.log_mul (by norm_num) hp.ne'] at eq
    rw [Real.log_mul (by norm_num) hK.ne'] at logMul
    linarith
  simpa only [Real.exp_add,Real.exp_log hK,Real.exp_log hp] using Real.exp_le_exp.mpr cmp

/-- Uniform absorption of the cycle and geodesic losses in Section IV:
once x is at least the cubic starting size, a fixed multiple of
ell + 2 + log²(2x) costs less than c x / (2 log(2x)). -/
theorem eventual_cycle_path_loss (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ g : ℕ, ∀ ℓ x : ℕ, g ≤ ℓ → (ℓ+2)^3 ≤ x →
      A*((ℓ:ℝ)+2 + (Real.log (2*(x:ℝ)))^2) < c*x/(2*Real.log (2*(x:ℝ))) := by
  let ε := c/(16*A)
  have small := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/2)).bound
    (show 0 < ε by dsimp [ε]; positivity)
  obtain ⟨z,hz⟩ := eventually_atTop.1 small
  obtain ⟨g,hg⟩ := exists_nat_ge (max z (Real.exp 1))
  refine ⟨g,?_⟩
  intro ℓ x big cubic
  let y := 2*(x:ℝ)
  have ell : (ℓ:ℝ)+2 ≤ y := by dsimp [y]; exact_mod_cast (show ℓ+2 ≤ 2*x by have h : ℓ+2 ≤ (ℓ+2)^3 := Nat.le_self_pow (by decide) _; omega)
  have yz : max z (Real.exp 1) ≤ y := by
    have gl : (g:ℝ) ≤ ℓ := by exact_mod_cast big
    linarith
  have logone : 1 ≤ Real.log y := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right ..).trans yz)
  have yPos : 0 < y := (Real.exp_pos 1).trans_le ((le_max_right ..).trans yz)
  have root := Real.sq_sqrt yPos.le
  have sqrtOne : 1 ≤ Real.sqrt y := by
    have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)
    have hy := (le_max_right z (Real.exp 1)).trans yz
    nlinarith [Real.sqrt_nonneg y]
  have ellRoot : (ℓ:ℝ)+2 ≤ Real.sqrt y := by
    have bound : ((ℓ:ℝ)+2)^3 ≤ x := by exact_mod_cast cubic
    dsimp [y] at root
    nlinarith [sq_nonneg (ℓ:ℝ),Real.sqrt_nonneg y,
      mul_nonneg (sq_nonneg ((ℓ:ℝ)+2)) (by positivity : 0 ≤ (ℓ:ℝ)+1)]
  have poly : (Real.log y)^3 ≤ ε*Real.sqrt y := by
    have h := hz y ((le_max_left ..).trans yz)
    rw [← Real.sqrt_eq_rpow] at h
    simpa [abs_of_nonneg (by linarith : 0 ≤ Real.log y),abs_of_nonneg (Real.sqrt_nonneg y),
      abs_of_nonneg (by positivity : 0 ≤ (Real.log y)^3)] using h
  have logLe : Real.log y ≤ (Real.log y)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr logone) (sq_nonneg (Real.log y)),
      mul_nonneg (sub_nonneg.mpr logone) (by linarith : 0 ≤ Real.log y)]
  have epos : 0 ≤ ε := by dsimp [ε]; positivity
  have first := mul_le_mul ellRoot (logLe.trans poly) (by linarith : 0 ≤ Real.log y) (Real.sqrt_nonneg y)
  have second := mul_le_mul_of_nonneg_left (show Real.sqrt y ≤ y by nlinarith [mul_nonneg (sub_nonneg.mpr sqrtOne) (Real.sqrt_nonneg y)]) epos
  have ea : ε*A = c/16 := by dsimp [ε]; field_simp
  change A*((ℓ:ℝ)+2+(Real.log y)^2) < c*x/(2*Real.log y)
  rw [lt_div_iff₀ (by linarith)]
  have grouped : ((ℓ:ℝ)+2+(Real.log y)^2)*Real.log y ≤ 2*(ε*y) := by
    nlinarith [show Real.sqrt y*(ε*Real.sqrt y) = ε*y by calc _ = ε*(Real.sqrt y)^2 := by ring
                                                       _ = _ := by rw [root]]
  have scaled := mul_le_mul_of_nonneg_left grouped hA.le
  have identity : A*(2*(ε*y)) = c*x/4 := by dsimp [y]; nlinarith only [congrArg (fun w : ℝ => 4*w*x) ea]
  rw [identity] at scaled
  nlinarith only [scaled,mul_pos hc (by dsimp [y] at yPos; linarith : 0 < (x:ℝ))]

end Erdos64.FixedOrdinaryGirth
