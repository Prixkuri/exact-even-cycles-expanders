import Erdos64.ExpanderDegreeExposedVertices
import Erdos64.ExpanderClosingUnion

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private bridge_const bridge_mono bridge_add from Erdos64.ExpanderPairedBridges
open private walkMean_mono walkMean_const walkMean_add walkMean_scale from Erdos64.ExpanderWalkWindows
open private weightedTraceMean_add from Erdos64.ExpanderDegreeCovariance
open private indicator_nn from Erdos64.ExpanderDegreeRetention
open private positiveVolume from Erdos64.ExpanderDegreePairCollisions
open private walk_union from Erdos64.ExpanderClosingCollisions

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem weight_mean_mono (π : V → ℝ) (nn : ∀ u,0 ≤ π u) {f g : V → ℝ}
    (le : ∀ u,f u ≤ g u) : (∑ u,π u*f u) ≤ ∑ u,π u*g u :=
  sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (le u) (nn u)

theorem weightedClosingMean_mono (π : V → ℝ) (K : Matrix V V ℝ)
    (nnπ : ∀ u,0 ≤ π u) (nn : ∀ u v,0 ≤ K u v) {m T L N : ℕ}
    {F J : ClosingSample V → ℝ} (le : ∀ s,F s ≤ J s) :
    weightedClosingMean π K m T L N F ≤ weightedClosingMean π K m T L N J := by
  unfold weightedClosingMean
  apply weight_mean_mono π nnπ
  intro a
  apply weight_mean_mono π nnπ
  intro b
  apply weight_mean_mono π nnπ
  intro c
  unfold closingMean
  apply bridge_mono K nn; intro p
  apply bridge_mono K nn; intro q
  apply walkMean_mono K nn; intro xs _
  apply walkMean_mono K nn; intro ys _
  apply walkMean_mono K nn; intro zs _
  apply bridge_mono K nn; intro r
  apply bridge_mono K nn; intro t
  exact le _

theorem degree_closing_union_bound (π : V → ℝ) (K : Matrix V V ℝ)
    (nnπ : ∀ u,0 ≤ π u) (nn : ∀ u v,0 ≤ K u v) {m T L N : ℕ}
    (P Q : ClosingSample V → Prop) :
    weightedClosingMean π K m T L N (fun s ↦ eventIndicator (P s ∨ Q s)) ≤
      weightedClosingMean π K m T L N (fun s ↦ eventIndicator (P s)) +
      weightedClosingMean π K m T L N (fun s ↦ eventIndicator (Q s)) := by
  have le := weightedClosingMean_mono π K nnπ nn (m := m) (T := T) (L := L) (N := N)
    (F := fun s ↦ eventIndicator (P s ∨ Q s))
    (J := fun s ↦ eventIndicator (P s) + eventIndicator (Q s))
    (fun s ↦ by by_cases p : P s <;> by_cases q : Q s <;> simp [eventIndicator,p,q])
  simpa only [weightedClosingMean,closingMean_add K _ _ _ _ _ _ _ _ _,
    mul_add,sum_add_distrib] using le

omit [DecidableEq V] in
private theorem nested_weighted_trace_mono (π : V → ℝ) (K : Matrix V V ℝ)
    (nnπ : ∀ u,0 ≤ π u) (nn : ∀ u v,0 ≤ K u v) (N : ℕ)
    {F J : List V → List V → List V → ℝ} (le : ∀ xs ys zs,F xs ys zs ≤ J xs ys zs) :
    weightedTraceMean π K N (fun xs ↦ weightedTraceMean π K N
      (fun ys ↦ weightedTraceMean π K N (F xs ys))) ≤
    weightedTraceMean π K N (fun xs ↦ weightedTraceMean π K N
      (fun ys ↦ weightedTraceMean π K N (J xs ys))) :=
  weightedTraceMean_mono nnπ nn N fun xs ↦ weightedTraceMean_mono nnπ nn N
    fun ys ↦ weightedTraceMean_mono nnπ nn N (le xs ys)

theorem degree_anyWalk_bound (π : V → ℝ) (K : Matrix V V ℝ) (mass : ∑ u,π u = 1)
    (nnπ : ∀ u,0 ≤ π u) (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v) (P : List V → Prop) :
    weightedClosingMean π K m T L N (fun s ↦ eventIndicator (anyWalk P s)) ≤
      3*weightedTraceMean π K N (fun s ↦ eventIndicator (P s)) := by
  unfold anyWalk
  rw [weightedClosingMean_walks π K row pos (fun xs ys zs ↦ eventIndicator (P xs ∨ P ys ∨ P zs))]
  let f (xs : List V) := eventIndicator (P xs)
  have le := nested_weighted_trace_mono π K nnπ nn N
    (F := fun xs ys zs ↦ eventIndicator (P xs ∨ P ys ∨ P zs))
    (J := fun xs ys zs ↦ f xs + f ys + f zs)
    (fun xs ys zs ↦ by by_cases a : P xs <;> by_cases b : P ys <;> by_cases c : P zs <;>
      norm_num [eventIndicator,f,a,b,c])
  apply le.trans_eq
  simp only [weightedTraceMean_add,weightedTraceMean_const mass row]
  ring

theorem degree_anyPair_bound (π : V → ℝ) (K : Matrix V V ℝ) (mass : ∑ u,π u = 1)
    (nnπ : ∀ u,0 ≤ π u) (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    {m T L N : ℕ} (pos : ∀ u v,0 < (K^(2*L)) u v) (P : List V → List V → Prop) :
    weightedClosingMean π K m T L N (fun s ↦ eventIndicator (anyPair P s)) ≤
      3*weightedTraceMean π K N (fun xs ↦ weightedTraceMean π K N
        (fun ys ↦ eventIndicator (P xs ys))) := by
  unfold anyPair
  rw [weightedClosingMean_walks π K row pos
    (fun xs ys zs ↦ eventIndicator (P xs ys ∨ P xs zs ∨ P ys zs))]
  let f (xs ys : List V) := eventIndicator (P xs ys)
  have le := nested_weighted_trace_mono π K nnπ nn N
    (F := fun xs ys zs ↦ eventIndicator (P xs ys ∨ P xs zs ∨ P ys zs))
    (J := fun xs ys zs ↦ f xs ys + f xs zs + f ys zs)
    (fun xs ys zs ↦ by by_cases a : P xs ys <;> by_cases b : P xs zs <;> by_cases c : P ys zs <;>
      norm_num [eventIndicator,f,a,b,c])
  apply le.trans_eq
  simp only [weightedTraceMean_add,weightedTraceMean_const mass row]
  ring

private theorem bridge_scale (K : Matrix V V ℝ) (N : ℕ) (u v : V) (c : ℝ) (F : List V → ℝ) :
    bridgeMean K N u v (fun xs ↦ c*F xs) = c*bridgeMean K N u v F := by
  unfold bridgeMean
  simp_rw [mul_left_comm (eventIndicator _) c,walkMean_scale]
  exact mul_div_assoc c _ _

variable [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeTerminalHit (r D m T L : ℕ) (s : ClosingSample V) : Prop :=
  let P := stoppedPrefix (V := V) m T
  let A := degreeExposedVertices G r D s.initialLeft s.initialRight
    (P s.first) (P s.second) (P s.third)
  hitsAt (range (2*L+1)) A s.terminalLeft ∨ hitsAt (range (2*L+1)) A s.terminalRight

private theorem degree_terminal_hit_fixed_starts (mind : ∀ u,3 ≤ G.degree u)
    {r D m T L N : ℕ} (room : T+L ≤ N) (a b c : V)
    (mix : RelativeMixing (degreeMass G) (halfLazy G) L) :
    let π := degreeMass G
    let K := halfLazy G
    let d := rootedBallBound D r * ((D : ℝ)/(3*Fintype.card V))
    let M (xs : List V) := (xs.map π).sum
    let Q (xs : List V) := (xs.map (fun x ↦ π x+d)).sum
    let C := (16/3 : ℝ)*(((2*L : ℕ):ℝ)+1)
    closingMean K m T L N a b c (fun s ↦ eventIndicator (degreeTerminalHit G r D m T L s)) ≤
      C*((bridgeMean K (2*L) a b M + bridgeMean K (2*L) a c M) +
        (walkMean K N a Q + walkMean K N b Q + walkMean K N c Q)) := by
  intro π K d M Q C
  have degPos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have ν := positiveVolume G mind
  have πpos (u : V) : 0 < π u := div_pos (Nat.cast_pos.mpr (degPos u)) ν
  have nn := halfLazy_nonneg G
  have row := fun u ↦ halfLazy_row G u (degPos u)
  have bal := halfLazy_balanced G degPos
  have pos (u v : V) : 0 < (K^(2*L)) u v := mix.bridge_pos πpos u v
  have Cnn : 0 ≤ C := by dsimp [C]; positivity
  let P := stoppedPrefix (V := V) m T
  let E := extendedEndpoint (V := V) m T L
  let A (p q xs ys zs : List V) := degreeExposedVertices G r D p q xs ys zs
  let hit (S : Finset V) (xs : List V) := hitsAt (range (2*L+1)) S xs
  let F (p q xs ys zs : List V) (u v w : V) :=
    bridgeMean K (2*L) u v (fun x ↦ bridgeMean K (2*L) u w
      (fun y ↦ eventIndicator (hit (A p q xs ys zs) x ∨ hit (A p q xs ys zs) y)))
  have bound (p q : List V) :
      threeWalkMean K N a b c (fun xs ys zs ↦ F p q (P xs) (P ys) (P zs) (E xs a) (E ys b) (E zs c)) ≤
       C*(M p + M q + (walkMean K N a Q + walkMean K N b Q + walkMean K N c Q)) := by
    rw [threeWalkMean_resample K row room m a b c (F p q)]
    have cmp : threeWalkMean K N a b c (fun xs ys zs ↦
          pairedBridgeMean K L ((P xs).getLastD a) ((P ys).getLastD b) ((P zs).getLastD c)
            (fun x y ↦ eventIndicator (hit (A p q (P xs) (P ys) (P zs)) x ∨
              hit (A p q (P xs) (P ys) (P zs)) y))) ≤
        threeWalkMean K N a b c (fun xs ys zs ↦ C*(M p + M q + (Q xs + Q ys + Q zs))) := by
      apply walkMean_mono K nn
      intro xs _
      apply walkMean_mono K nn
      intro ys _
      apply walkMean_mono K nn
      intro zs _
      exact (degree_paired_bridge_hits_bound π K bal πpos nn row mix ((P xs).getLastD a)
        ((P ys).getLastD b) ((P zs).getLastD c) (A p q (P xs) (P ys) (P zs))).trans
        (mul_le_mul_of_nonneg_left (degreeExposedVertices_mass_le G mind r D m T p q xs ys zs) Cnn)
    refine cmp.trans_eq ?_
    simp only [threeWalkMean,walkMean_scale,walkMean_add,walkMean_const K row]
  unfold closingMean
  have first := bridge_mono K nn (N := 2*L) (u := a) (v := b) (fun p ↦
    bridge_mono K nn (N := 2*L) (u := a) (v := c) (fun q ↦ bound p q))
  refine first.trans_eq ?_
  simp only [bridge_scale,bridge_add,bridge_const K row (pos ..)]

omit [DecidableEq V] [Nonempty V] in
private noncomputable def vertexMean (π : V → ℝ) (F : V → ℝ) : ℝ := ∑ a,π a * F a

omit [DecidableEq V] [Nonempty V] in
private theorem vertexMean_const (π : V → ℝ) (mass : ∑ u,π u = 1) (c : ℝ) :
    vertexMean π (fun _ ↦ c) = c := by
  rw [vertexMean,← sum_mul,mass,one_mul]

omit [DecidableEq V] [Nonempty V] in
private theorem vertexMean_add (π : V → ℝ) (F J : V → ℝ) :
    vertexMean π (fun u ↦ F u + J u) = vertexMean π F + vertexMean π J := by
  simp only [vertexMean,mul_add,sum_add_distrib]

omit [DecidableEq V] [Nonempty V] in
private theorem vertexMean_scale (π : V → ℝ) (c : ℝ) (F : V → ℝ) :
    vertexMean π (fun u ↦ c*F u) = c*vertexMean π F := by
  simp only [vertexMean,mul_sum,mul_left_comm (π _) c]

theorem degree_terminal_hit_bound (mind : ∀ u,3 ≤ G.degree u)
    {r D m T L N : ℕ} (room : T+L ≤ N)
    (mix : RelativeMixing (degreeMass G) (halfLazy G) L) :
    let π := degreeMass G
    let K := halfLazy G
    let χ := ∑ u,(π u)^2
    let d := rootedBallBound D r * ((D : ℝ)/(3*Fintype.card V))
    let W : ℝ := ((2*L : ℕ):ℝ)+1
    weightedClosingMean π K m T L N (fun s ↦ eventIndicator (degreeTerminalHit G r D m T L s)) ≤
      (16/3 : ℝ)*W*(3*W*χ + 3*(N+1)*(χ+d)) := by
  intro π K χ d W
  let M (xs : List V) := (xs.map π).sum
  let Q (xs : List V) := (xs.map (fun x ↦ π x+d)).sum
  let B (a b : V) := bridgeMean K (2*L) a b M
  let J (a : V) := walkMean K N a Q
  let C := (16/3 : ℝ)*W
  have degPos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have ν := positiveVolume G mind
  have πpos (u : V) : 0 < π u := div_pos (Nat.cast_pos.mpr (degPos u)) ν
  have nn := halfLazy_nonneg G
  have row := fun u ↦ halfLazy_row G u (degPos u)
  have bal := halfLazy_balanced G degPos
  have mass : ∑ u, π u = 1 := degreeMass_sum G ν
  have start : weightedClosingMean π K m T L N (fun s ↦ eventIndicator (degreeTerminalHit G r D m T L s)) ≤
      vertexMean π (fun a ↦ vertexMean π (fun b ↦ vertexMean π (fun c ↦
        C*((B a b + B a c) + (J a + J b + J c))))) :=
    weight_mean_mono π (fun u ↦ (πpos u).le) fun a ↦
      weight_mean_mono π (fun u ↦ (πpos u).le) fun b ↦
        weight_mean_mono π (fun u ↦ (πpos u).le) fun c ↦
          degree_terminal_hit_fixed_starts G mind room a b c mix
  have estB : vertexMean π (fun a ↦ vertexMean π (B a)) ≤ (3/2)*W*χ := by
    have le := stationary_bridge_sum_vertices π K bal πpos nn row mix π (fun u ↦ (πpos u).le)
    simpa only [vertexMean,B,M,W,χ,mul_sum,mul_assoc,pow_two] using le
  have estJ : vertexMean π J = (N+1)*(χ+d) := by
    change weightedTraceMean π K N Q = _
    rw [weighted_trace_sum_vertices π K bal row]
    simp only [mul_add,sum_add_distrib,← sum_mul,mass,one_mul,χ,pow_two]
  apply start.trans
  simp only [vertexMean_scale,vertexMean_add,vertexMean_const π mass,estJ]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [C,W]; positivity)
  linarith only [estB]

omit [Nonempty V] in
theorem walk_hits_weighted_le (π : V → ℝ) (K : Matrix V V ℝ)
    (nn : ∀ u v,0 ≤ K u v) (row : ∀ u,∑ v,K u v = 1)
    (N : ℕ) (u : V) (I : Finset ℕ) (A : Finset V) (valid : ∀ j ∈ I,j ≤ N)
    {d : ℝ} (mix : ∀ j ∈ I,∀ x ∈ A,(K^j) u x ≤ d*π x) :
    walkMean K N u (fun xs ↦ eventIndicator (hitsAt I A xs)) ≤ I.card*d*(∑ v ∈ A,π v) := by
  apply (walk_union K nn N u I _).trans
  calc
    _ ≤ ∑ j ∈ I,∑ v ∈ A,d*π v := by
      apply sum_le_sum
      intro j hj
      apply (walk_union K nn N u A _).trans
      apply sum_le_sum
      intro v hv
      rw [walkMean_vertex K row (valid j hj)]
      exact mix j hj v hv
    _ = _ := by simp [← mul_sum,mul_assoc]

def degreeInitialHit (r D L N : ℕ) (s : ClosingSample V) : Prop :=
  anyWalk (hitsAt (Ioc L N) (guardedVertices G r D (s.initialLeft ++ s.initialRight))) s

private theorem degree_initial_hit_fixed_starts (mind : ∀ u,3 ≤ G.degree u)
    (r D m T L N : ℕ) (a b c : V) (mix : RelativeMixing (degreeMass G) (halfLazy G) L) :
    let π := degreeMass G
    let K := halfLazy G
    let d := rootedBallBound D r * ((D : ℝ)/(3*Fintype.card V))
    let Q (xs : List V) := (xs.map (fun x ↦ π x+d)).sum
    closingMean K m T L N a b c (fun s ↦ eventIndicator (degreeInitialHit G r D L N s)) ≤
      4*(N+1)*(bridgeMean K (2*L) a b Q + bridgeMean K (2*L) a c Q) := by
  intro π K d Q
  have degPos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have ν := positiveVolume G mind
  have πpos (u : V) : 0 < π u := div_pos (Nat.cast_pos.mpr (degPos u)) ν
  have nn := halfLazy_nonneg G
  have row := fun u ↦ halfLazy_row G u (degPos u)
  have pos (u v : V) : 0 < (K^(2*L)) u v := mix.bridge_pos πpos u v
  let A (p q : List V) := guardedVertices G r D (p ++ q)
  let P (p q xs : List V) := hitsAt (Ioc L N) (A p q) xs
  have bound (p q : List V) :
      threeWalkMean K N a b c (fun xs ys zs ↦ eventIndicator (P p q xs ∨ P p q ys ∨ P p q zs)) ≤
        4*(N+1)*(Q p + Q q) := by
    let F (xs : List V) := eventIndicator (P p q xs)
    have le : threeWalkMean K N a b c (fun xs ys zs ↦ eventIndicator (P p q xs ∨ P p q ys ∨ P p q zs)) ≤
        walkMean K N a F + walkMean K N b F + walkMean K N c F := by
      have point : threeWalkMean K N a b c (fun xs ys zs ↦ eventIndicator (P p q xs ∨ P p q ys ∨ P p q zs)) ≤
          threeWalkMean K N a b c (fun xs ys zs ↦ F xs + F ys + F zs) := by
        apply walkMean_mono K nn; intro xs _
        apply walkMean_mono K nn; intro ys _
        apply walkMean_mono K nn; intro zs _
        by_cases hx : P p q xs <;> by_cases hy : P p q ys <;> by_cases hz : P p q zs <;>
          norm_num [eventIndicator,F,hx,hy,hz]
      exact point.trans_eq (by simp only [threeWalkMean,walkMean_add,walkMean_const K row])
    have boundAt (u : V) : walkMean K N u F ≤ ((N:ℝ)+1)*(4/3)*(Q p+Q q) := by
      have cost := walk_hits_weighted_le π K nn row N u (Ioc L N) (A p q)
        (fun j hj ↦ (mem_Ioc.mp hj).2)
        (d := 4/3) (fun j hj x _ ↦ (mix j (mem_Ioc.mp hj).1.le u x).2)
      have size : ((Ioc L N).card : ℝ) ≤ N+1 := by
        exact_mod_cast (show (Ioc L N).card ≤ N+1 by rw [Nat.card_Ioc]; omega)
      have mass : ∑ v ∈ A p q,π v ≤ Q p+Q q := by
        simpa only [List.map_append,List.sum_append] using guardedVertices_mass_le G mind r D (p++q)
      have mul := mul_le_mul (mul_le_mul_of_nonneg_right size (by norm_num : (0:ℝ) ≤ 4/3)) mass
        (sum_nonneg fun u _ ↦ (πpos u).le) (by positivity)
      exact cost.trans mul
    refine le.trans ?_
    linarith only [boundAt a,boundAt b,boundAt c]
  unfold closingMean
  simp only [degreeInitialHit,anyWalk,bridge_const K row (pos ..)]
  have mixBound := bridge_mono K nn (N := 2*L) (u := a) (v := b) (fun p ↦
    bridge_mono K nn (N := 2*L) (u := a) (v := c) (fun q ↦ bound p q))
  refine mixBound.trans_eq ?_
  simp only [bridge_scale,bridge_add,bridge_const K row (pos ..)]

theorem degree_initial_hit_bound (mind : ∀ u,3 ≤ G.degree u) (r D m T L N : ℕ)
    (mix : RelativeMixing (degreeMass G) (halfLazy G) L) :
    let π := degreeMass G
    let K := halfLazy G
    let χ := ∑ u,(π u)^2
    let d := rootedBallBound D r * ((D : ℝ)/(3*Fintype.card V))
    let W : ℝ := ((2*L : ℕ):ℝ)+1
    weightedClosingMean π K m T L N (fun s ↦ eventIndicator (degreeInitialHit G r D L N s)) ≤
      12*(N+1)*W*(χ+d) := by
  intro π K χ d W
  let Q (xs : List V) := (xs.map (fun x ↦ π x+d)).sum
  let B (a b : V) := bridgeMean K (2*L) a b Q
  have degPos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have ν := positiveVolume G mind
  have πpos (u : V) : 0 < π u := div_pos (Nat.cast_pos.mpr (degPos u)) ν
  have nn := halfLazy_nonneg G
  have row := fun u ↦ halfLazy_row G u (degPos u)
  have bal := halfLazy_balanced G degPos
  have mass : ∑ u, π u = 1 := degreeMass_sum G ν
  have dNN : 0 ≤ d := by dsimp [d]; positivity
  have start : weightedClosingMean π K m T L N (fun s ↦ eventIndicator (degreeInitialHit G r D L N s)) ≤
      vertexMean π (fun a ↦ vertexMean π (fun b ↦ vertexMean π (fun c ↦
        (4*(N+1))*(B a b + B a c)))) :=
    weight_mean_mono π (fun u ↦ (πpos u).le) fun a ↦
      weight_mean_mono π (fun u ↦ (πpos u).le) fun b ↦
        weight_mean_mono π (fun u ↦ (πpos u).le) fun c ↦
          degree_initial_hit_fixed_starts G mind r D m T L N a b c mix
  have estB : vertexMean π (fun a ↦ vertexMean π (B a)) ≤ (3/2)*W*(χ+d) := by
    have le := stationary_bridge_sum_vertices π K bal πpos nn row mix
      (fun x ↦ π x+d) (fun u ↦ add_nonneg (πpos u).le dNN)
    simpa only [vertexMean,B,Q,W,χ,mul_sum,mul_assoc,pow_two,mul_add,sum_add_distrib,← sum_mul,mass,one_mul]
      using le
  apply start.trans
  simp only [vertexMean_scale,vertexMean_add,vertexMean_const π mass]
  calc
    _ ≤ (4*(N+1))*((3/2)*W*(χ+d) + (3/2)*W*(χ+d)) :=
      mul_le_mul_of_nonneg_left (add_le_add estB estB) (by positivity)
    _ = _ := by ring

def degreeSelfCollision (r D L N : ℕ) (xs : List V) : Prop :=
  ∃ i ∈ range (N+1), ∃ j ∈ range (N+1), i+L < j ∧ degreeTraceCollisionAt G (2*r) D i j xs xs

def degreeCrossCollision (r D N : ℕ) (xs ys : List V) : Prop :=
  ∃ i ∈ range (N+1), ∃ j ∈ range (N+1), degreeTraceCollisionAt G (2*r) D i j xs ys

/-- All four bridge and free-trajectory tests refer to the same sample. -/
def degreeClosingBad (r D m T L N : ℕ) (shortfall : List V → Prop) (s : ClosingSample V) : Prop :=
  anyWalk shortfall s ∨ anyWalk (degreeSelfCollision G r D L N) s ∨
    anyPair (degreeCrossCollision G r D N) s ∨
    degreeInitialHit G r D L N s ∨ degreeTerminalHit G r D m T L s

noncomputable def degreeClosingCollisionCost (r D L N n : ℕ) (χ : ℝ) : ℝ :=
  let d := rootedBallBound D r * ((D : ℝ)/(3*n))
  let e := (1 + 2*(rootedBallBound D (2*r) : ℝ)*(D:ℝ)/3)*χ
  let W : ℝ := ((2*L : ℕ):ℝ)+1
  7*(N+1)^2*e + 12*(N+1)*W*(χ+d) + (16/3)*W*(3*W*χ + 3*(N+1)*(χ+d))

theorem degreeClosingBad_bound (mind : ∀ u,3 ≤ G.degree u) {r D m T L N : ℕ}
    (room : T+L ≤ N) (mix : RelativeMixing (degreeMass G) (halfLazy G) L) (shortfall : List V → Prop) :
    let π := degreeMass G
    let K := halfLazy G
    weightedClosingMean π K m T L N (fun s ↦ eventIndicator (degreeClosingBad G r D m T L N shortfall s)) ≤
      3*weightedTraceMean π K N (fun xs ↦ eventIndicator (shortfall xs)) +
        degreeClosingCollisionCost r D L N (Fintype.card V) (∑ u,(π u)^2) := by
  intro π K
  have degPos (u : V) : 0 < G.degree u := (Nat.zero_lt_succ 2).trans_le (mind u)
  have ν := positiveVolume G mind
  have πpos (u : V) : 0 < π u := div_pos (Nat.cast_pos.mpr (degPos u)) ν
  have πnn (u : V) : 0 ≤ π u := (πpos u).le
  have mass : ∑ u,π u = 1 := degreeMass_sum G ν
  have nn := halfLazy_nonneg G
  have row := fun u ↦ halfLazy_row G u (degPos u)
  have pos (u v : V) : 0 < (K^(2*L)) u v := mix.bridge_pos πpos u v
  have U := degree_closing_union_bound π K πnn nn (m := m) (T := T) (L := L) (N := N)
  have W := degree_anyWalk_bound π K mass πnn nn row (m := m) (T := T) (N := N) pos
  have A := degree_anyPair_bound π K mass πnn nn row (m := m) (T := T) (N := N) pos
  have self := (W (degreeSelfCollision G r D L N)).trans
    (mul_le_mul_of_nonneg_left (degree_far_trace_bound G mind (2*r) D L N
      (fun t ht u v ↦ (mix t ht u v).2)) (by norm_num))
  have pair := (A (degreeCrossCollision G r D N)).trans
    (mul_le_mul_of_nonneg_left (degree_cross_trace_bound G mind (2*r) D N N) (by norm_num))
  have init := degree_initial_hit_bound G mind r D m T L N mix
  have term := degree_terminal_hit_bound G mind room mix (r := r) (D := D) (m := m)
  unfold degreeClosingBad
  apply (U _ _).trans
  apply (add_le_add (W shortfall) (U _ _)).trans
  apply add_le_add_left
  apply (add_le_add self (U _ _)).trans
  apply (add_le_add_left (add_le_add pair (U _ _)) _).trans
  exact (add_le_add_left (add_le_add_left (add_le_add init term) _) _).trans_eq (by
    unfold degreeClosingCollisionCost
    ring)

end Erdos64.ExpanderDegreeMoments
