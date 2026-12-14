import Erdos64.IncidenceMarking

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def packingGrowth (D q : ℕ) := 1 + ∑ i : Fin (q+1), D*(2^(i.val+1)-1)

/-- Enlarge a set by all interiors of maximal route families at the
specified powers of two. Overlap between different lengths is allowed. -/
theorem incidence_layer (D q : ℕ) (bound : ∀ S : Finset V, ∀ i : Fin (q+1),
    ∀ P : RoutePacking G S (2^(i.val+1)), P.family.card ≤ D*S.card) (S : Finset V) :
    ∃ A : Finset V, S ⊆ A ∧ A.card ≤ packingGrowth D q*S.card ∧
      ∃ P : ∀ i : Fin (q+1), RoutePacking G S (2^(i.val+1)),
        ∀ i, (P i).family.biUnion id ⊆ A := by
  classical
  let P := fun i : Fin (q+1) => (exists_route_packing G S (2^(i.val+1))).some
  let I (i : Fin (q+1)) := (P i).family.biUnion id
  let A := S ∪ Finset.univ.biUnion I
  refine ⟨A,Finset.subset_union_left,?_,P,fun i => fun v hv =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,by simp,hv⟩)⟩
  have row (i : Fin (q+1)) : (I i).card ≤ (D*(2^(i.val+1)-1))*S.card := by
    have h := (RoutePacking.union_bound G (P i)).trans (Nat.mul_le_mul_right _ (bound S i (P i)))
    simpa [I,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have sum := (Finset.card_biUnion_le (s := Finset.univ) (t := I)).trans (Finset.sum_le_sum fun i _ => row i)
  rw [← Finset.sum_mul] at sum
  simpa [packingGrowth,add_mul] using (Finset.card_union_le S (Finset.univ.biUnion I)).trans
    (Nat.add_le_add_left sum S.card)

/-- Among h successive inclusions there is one whose closed neighborhood
gains at most n/h vertices. Its upper set is still bounded by C^h|X|. -/
theorem exists_thin_incidence_layer (D q h : ℕ) (hh : 0 < h)
    (bound : ∀ S : Finset V, ∀ i : Fin (q+1),
      ∀ P : RoutePacking G S (2^(i.val+1)), P.family.card ≤ D*S.card) (X : Finset V) :
    ∃ S A : Finset V, X ⊆ S ∧ S ⊆ A ∧ A.card ≤ (packingGrowth D q)^h*X.card ∧
      h*(closedNeighbors G A \ closedNeighbors G S).card ≤ Fintype.card V ∧
      ∃ P : ∀ i : Fin (q+1), RoutePacking G S (2^(i.val+1)), ∀ i, (P i).family.biUnion id ⊆ A := by
  classical
  choose next sub cost families using incidence_layer G D q bound
  let seq : ℕ → Finset V := fun j => next^[j] X
  have succ (j) : seq (j+1) = next (seq j) := Function.iterate_succ_apply' .. 
  have start (j) : X ⊆ seq j := by
    induction j with
    | zero => exact Finset.Subset.refl _
    | succ j ih => exact ih.trans (succ j ▸ sub (seq j))
  let C := packingGrowth D q
  have sized (j) : (seq j).card ≤ C^j*X.card := by
    induction j with
    | zero => simp [seq]
    | succ j ih =>
      rw [succ,pow_succ']
      exact (cost _).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C ih)
  let N (j) := (closedNeighbors G (seq j)).card
  let gain (j) := (closedNeighbors G (next (seq j)) \ closedNeighbors G (seq j)).card
  have step (j) : N (j+1) = N j + gain j := by
    simp only [N,gain,succ,Finset.card_sdiff_of_subset (closedNeighbors_mono G (sub _))]
    have := Finset.card_le_card (closedNeighbors_mono G (sub (seq j)))
    omega
  have small : ∃ j < h, h*gain j ≤ Fintype.card V := by
    by_contra! all
    have growth (i) (le : i ≤ h) : i*Fintype.card V+i ≤ h*(N i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have previous := ih (by omega)
        have jump := all i (by omega)
        rw [Nat.succ_mul,step,Nat.mul_add]
        omega
    have g := growth h le_rfl
    have limit := Nat.mul_le_mul_left h (Finset.card_le_univ (closedNeighbors G (seq h)))
    change h*N h ≤ _ at limit
    omega
  obtain ⟨j,hj,tight⟩ := small
  have cp : 0 < C := by dsimp [C,packingGrowth]; omega
  refine ⟨seq j,next (seq j),start j,sub _,?_,tight,families _⟩
  rw [← succ]
  exact (sized _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right cp hj))

/-- The finite incidence estimate before choosing the three constants.
The only route-family input is the uniform bound on the number of paths
with endpoints in the old set. -/
theorem incidence_of_packing_bound (D q h : ℕ) (hq : 0 < q) (hh : 0 < h)
    (minG : ∀ v, 3 ≤ G.degree v)
    (cubicEnd : ∀ x y, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (avoid : ¬ HasPowerCycle G)
    (bound : ∀ S : Finset V, ∀ i : Fin (q+1),
      ∀ P : RoutePacking G S (2^(i.val+1)), P.family.card ≤ D*S.card)
    (X : Finset V) (long : ∀ v (p : (G.induce (↑X : Set V)ᶜ).Walk v v),
      p.IsCycle → 2^(q+1) < p.length) :
    ((∑ v ∈ X, G.degree v : ℕ):ℝ) ≤
      (6+36*(D:ℝ))*((packingGrowth D q:ℝ)^h*X.card) + 15*(Fintype.card V:ℝ)/h +
      3*G.edgeFinset.card*Real.exp (-((q:ℝ)/4*Real.log 2)) := by
  classical
  obtain ⟨S,A,xs,sa,size,thin,P,cover⟩ := exists_thin_incidence_layer G D q h hh bound X
  let F := G.induce (↑A : Set V)ᶜ
  let M := incidenceMarks G S A
  let U := (Finset.univ.filter fun v => F.degree v ≤ 1).card
  let B := ((Finset.univ.filter fun v => F.degree v = 2) \ M).card
  let decay := Real.exp (-((q:ℝ)/4*Real.log 2))
  have mark₂ (v) (hv : v ∈ M) : F.degree v = 2 := (Finset.mem_filter.mp hv).2.1
  have attached (v) (hv : v ∈ M) : ∃ a ∈ S, G.Adj a v.val := (Finset.mem_filter.mp hv).2.2
  let i := G.induceHomOfLE (show (↑A : Set V)ᶜ ≤ (↑X : Set V)ᶜ from
    fun _ off hx => off (sa (xs hx)))
  have marks := dyadic_marked_count F M q hq mark₂
    (fun v p hp => by simpa using long _ (p.map i.toHom) (hp.map i.injective))
    (fun j hj x hx y hy ne p path => forbidden_after_route_packing G S A sa avoid (q+1) P cover M attached
      j (by omega) hx hy ne p path)
  have mr : (M.card:ℝ) ≤ 5*B+11*U+F.edgeFinset.card*decay := by
    dsimp only at marks
    convert marks using 1 <;> unfold B U decay <;> congr!
  obtain ⟨P₂⟩ := exists_route_packing G A 2
  have low := (low_vertices_le_two_edge_packing G A P₂ minG).trans (bound A ⟨0,by omega⟩ P₂)
  have ur : (U:ℝ) ≤ D*A.card := by exact_mod_cast low
  have b := unmarked_le_neighborhood_growth G S A sa minG
  have br : (B:ℝ) ≤ (Fintype.card V:ℝ)/h := by
    apply (le_div_iff₀ (by exact_mod_cast hh : (0:ℝ)<h)).mpr
    exact_mod_cast (Nat.mul_comm B h ▸ (Nat.mul_le_mul_left h b).trans thin : B*h ≤ Fintype.card V)
  have charge := incidence_sum_of_marks G X S A xs sa cubicEnd
  have cr : ((∑ v ∈ X, G.degree v:ℕ):ℝ) ≤ 6*A.card+3*U+3*M.card := by exact_mod_cast charge
  have ar : (A.card:ℝ) ≤ (packingGrowth D q:ℝ)^h*X.card := by exact_mod_cast size
  have ar' := mul_le_mul_of_nonneg_left ar (by positivity : (0:ℝ) ≤ 6+36*(D:ℝ))
  let inc := Embedding.induce (G := G) (↑A : Set V)ᶜ
  have edge := Fintype.card_le_of_injective _ inc.mapEdgeSet.injective
  have ec : (F.edgeFinset.card:ℝ) ≤ G.edgeFinset.card := by
    exact_mod_cast (show F.edgeFinset.card ≤ G.edgeFinset.card by simpa only [← Set.toFinset_card] using edge)
  have er := mul_le_mul_of_nonneg_right ec (show 0 ≤ decay from (Real.exp_pos _).le)
  change (F.edgeFinset.card:ℝ)*decay ≤ G.edgeFinset.card*decay at er
  change _ ≤ _ + _ + 3*G.edgeFinset.card*decay
  linear_combination cr + 3*mr + 36*ur + 15*br + 3*er + ar'

end Erdos64.FixedOrdinaryGirth
