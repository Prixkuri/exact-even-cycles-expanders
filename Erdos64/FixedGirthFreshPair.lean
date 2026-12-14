import Erdos64.FixedGirthLayerPair

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

/-- Depth of the cubic seed ball including the first exit edge. -/
def exitDepth (b ℓ : ℕ) : ℕ :=
  let j := Nat.clog 2 ((ℓ+2)^3)
  (500*b+1)^2+1000*b*j*(j+2)+1

theorem exitDepth_mono (b : ℕ) : Monotone (exitDepth b) := by
  intro x y h
  dsimp [exitDepth]
  have cmp := Nat.clog_mono_right 2 (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 3)
  gcongr

/-- A fixed girth threshold pays for the collar at every later girth;
it does not depend on the ambient order or the protected vertices. -/
theorem eventual_exitDepth (b : ℕ) : ∃ g : ℕ, ∀ ℓ ≥ g, 10*(exitDepth b ℓ+2) < ℓ := by
  let A := 100*(500*b+1)^2+1000000*b+100
  refine ⟨2^A,?_⟩
  intro ℓ big
  let n := Nat.log 2 (ℓ+2)
  have low : A ≤ n := (Nat.le_log_iff_pow_le (by decide) (by omega : ℓ+2 ≠ 0)).2 (by omega)
  have ten : 10 ≤ n := by dsimp [A] at low; omega
  have cube (j : ℕ) (hj : 10 ≤ j) : j^3 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2]
      have square : 3*j+4 ≤ j^2 := by nlinarith [Nat.mul_le_mul_left j hj]
      nlinarith [Nat.mul_le_mul_left j square]
  have power := Nat.pow_log_le_self 2 (by omega : ℓ+2 ≠ 0)
  change 2^n ≤ ℓ+2 at power
  let h := Nat.clog 2 ((ℓ+2)^3)
  have hj : h ≤ 3*(n+1) := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [Nat.mul_comm 3, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) (ℓ+2)).le 3
  have small : h*(h+2) ≤ 25*n^2 := by
    have := Nat.mul_le_mul (by omega : h ≤ 5*n) (by omega : h+2 ≤ 5*n)
    nlinarith
  have bound : 10*(exitDepth b ℓ+2)+3 ≤ A*n^2 := by
    change 10*((500*b+1)^2+1000*b*h*(h+2)+1+2)+3 ≤ A*n^2
    dsimp [A]
    have non : 1 ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n ten]
    nlinarith [Nat.mul_le_mul_left (10000*b) small,
      Nat.mul_le_mul_left ((500*b+1)^2) non]
  have lim := Nat.mul_le_mul_right (n^2) low
  nlinarith [cube n ten]

/-- Uniform fresh component for any protected set fitting the deletion
budget. The layer, shortest cycle, roots and both reservoirs are
constructed; only a short-cycle bound for admissible deletions is used. -/
theorem fresh_pair_after_deletions (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (W : Finset V) (gap K h m R k budget : ℕ),
      let P := exitDepth b K
      let radius := gap+(P+1000*b*m*(m+2)+K+2*R)
      g ≤ G.girth → 0 < k → k ≤ 2^h → P+1000*b*h*(h+2) ≤ R →
      (K+1)*(b+1)^(4*R) < 2^m →
      W.card*(b+1)^(radius+2*(Nat.log 2 K+1)*(2*P)) ≤ budget →
      (∀ X : Finset V, X.card ≤ budget → ∃ t ≤ K,
        HasCycleLength (G.induce ((Finset.univ \ X : Finset V) : Set V)) t) →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card < 2^(max (Nat.clog 2 ((K+2)^3)) (max m h)) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
      (∀ {u : V} (t : G.Walk u u) [NeZero t.length], t.IsCycle → 6 ≤ t.length →
        ∃ B : Finset (ZMod t.length), (∀ x ∈ B, 3 ≤ G.degree (t.getVert x.val)) ∧
          49*t.length ≤ 100*B.card ∧ ∀ x : ZMod t.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
      ∃ ℓ ≤ K, ∃ l d, (d = 1 ∨ d = 2 ∨ d = 4) ∧ 2*l+d ≤ K ∧
        ∃ B : ReservoirPair G Finset.univ k R l (l+d) (exitDepth b ℓ+1000*b*m*(m+2)),
          Disjoint B.vertices (regionBall G Finset.univ W gap) := by
  obtain ⟨g₁,build⟩ := remote_pair_of_marked_layer b
  obtain ⟨g₂,depth⟩ := eventual_exitDepth b
  refine ⟨max 8 (max g₁ g₂),?_⟩
  intro V _ _ G _ W gap K h m R k budget P radius girth pos target time pass fits short degrees expand marks
  let I := 2*(Nat.log 2 K+1)
  let X (i : ℕ) := regionBall G Finset.univ W (radius+i*(2*P))
  let L (i : ℕ) := Finset.univ \ X i
  let J (i : ℕ) := G.induce (L i : Set V)
  have cycles (i : ℕ) (le : i ≤ I) : ∃ t ≤ K, HasCycleLength (J i) t := by
    apply short
    exact (regionBall_card_upper G Finset.univ W b (fun x => (degrees x).2) _).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < b+1)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) radius))).trans fits)
  obtain ⟨i,hi,o,c,cycle,shortest,ratio,collar⟩ := select_girth_layer G W radius (2*P) K cycles
  have bounds (i : ℕ) (hi : i ≤ I) : G.girth ≤ (J i).girth ∧ (J i).girth ≤ K := by
    obtain ⟨t,tk,x,q,hq,len⟩ := cycles i hi
    obtain ⟨u,p,hp,eq⟩ := (J i).exists_girth_eq_length.mpr (fun ac => ac q hq)
    have lift := hp.map (Embedding.induce (G := G) (L i : Set V)).injective
      (f := (Embedding.induce (G := G) (L i : Set V)).toHom)
    exact ⟨by simpa only [Walk.length_map,← eq] using G.girth_le_length lift,
      ((J i).girth_le_length hq).trans (len ▸ tk)⟩
  let ℓ := (J i).girth
  have left := bounds i hi.le
  have right := bounds (i+1) hi
  change c.length = (J (i+1)).girth at shortest
  change 2*c.length ≤ 3*ℓ at ratio
  have lower : max 8 (max g₁ g₂) ≤ ℓ := girth.trans left.1
  have cmin : 8 ≤ c.length := by have := girth.trans right.1; omega
  have cmax : c.length ≤ K := shortest ▸ right.2
  have ep := exitDepth_mono b left.2
  change exitDepth b ℓ ≤ P at ep
  have tiny := depth ℓ (by omega)
  have sub : L (i+1) ⊆ L i := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hit => (Finset.mem_sdiff.mp hx).2 (
    (regionBall_mono G _ _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) radius)) hit)⟩
  have off : Disjoint (L (i+1)) (regionBall G Finset.univ W
      (gap+(exitDepth b ℓ+1000*b*m*(m+2)+c.length+2*R))) := by
    apply Finset.disjoint_left.mpr
    intro x hx near
    apply (Finset.mem_sdiff.mp hx).2
    apply regionBall_mono G _ _ _ near
    dsimp [radius]; omega
  have cutoff := Nat.clog_mono_right 2 (Nat.pow_le_pow_left (Nat.add_le_add_right left.2 2) 3)
  obtain ⟨l,d,step,total,B,_,dis⟩ := build G (L (i+1)) (L i) W gap sub c ℓ h m R k off cycle shortest cmin marks
    (by omega) (by change c.length+1+exitDepth b ℓ ≤ 3*ℓ; omega) pos target
    ((Nat.add_le_add_right ep _).trans time)
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_right cmax 1)).trans_lt pass)
    (by change 2*exitDepth b ℓ+c.length/2 < ℓ; omega)
    (fun x hx => (regionBall_mono G _ _ (Nat.mul_le_mul_left 2 ep)).trans (collar x hx))
    degrees (fun S non small => expand S non (small.trans_le (Nat.pow_le_pow_right (by decide)
      (max_le_max_right _ cutoff))))
  exact ⟨ℓ,left.2,l,d,step,total ▸ cmax,B,dis⟩

set_option exponentiation.threshold 512 in
/-- In cases A and C the numerical edge surplus supplies a new remote
component after any allowed deletion, including already completed chains. -/
theorem fresh_pair_of_surplus (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (W : Finset V) (gap h m R k budget surplus M : ℕ),
      let K := ⌈200000*Real.logb 2 (Real.logb 2 (15*(((b+1)*Fintype.card V : ℕ):ℝ)))⌉₊
      let P := exitDepth b K
      let radius := gap+(P+1000*b*m*(m+2)+K+2*R)
      g ≤ G.girth → 0 < k → k ≤ 2^h → P+1000*b*h*(h+2) ≤ R →
      (K+1)*(b+1)^(4*R) < 2^m →
      W.card*(b+1)^(radius+2*(Nat.log 2 K+1)*(2*P)) ≤ budget →
      0 < b → 0 < surplus → ¬ HasPowerCycle G →
      Fintype.card V+surplus+b*budget ≤ G.edgeFinset.card →
      (6*Fintype.card V ≤ 5*surplus ∨ (b ≤ 3 ∧ 49*Fintype.card V ≤ 100*surplus)) →
      2^(2^(400:ℕ)) ≤ M → b*M ≤ 2*surplus →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card < 2^(max (Nat.clog 2 ((K+2)^3)) (max m h)) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
      (∀ {u : V} (t : G.Walk u u) [NeZero t.length], t.IsCycle → 6 ≤ t.length →
        ∃ B : Finset (ZMod t.length), (∀ x ∈ B, 3 ≤ G.degree (t.getVert x.val)) ∧
          49*t.length ≤ 100*B.card ∧ ∀ x : ZMod t.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
      ∃ ℓ ≤ K, ∃ l d, (d = 1 ∨ d = 2 ∨ d = 4) ∧ 2*l+d ≤ K ∧
        ∃ B : ReservoirPair G Finset.univ k R l (l+d) (exitDepth b ℓ+1000*b*m*(m+2)),
          Disjoint B.vertices (regionBall G Finset.univ W gap) := by
  obtain ⟨g,build⟩ := fresh_pair_after_deletions b
  refine ⟨g,?_⟩
  intro V _ _ G _ W gap h m R k budget surplus M K P radius girth pos target time pass fits hb hs free room dense huge size deg expand marks
  refine build G W gap K h m R k budget girth pos target time pass fits ?_ deg expand marks
  intro X small
  obtain ⟨t,tk,cycle⟩ := short_cycle_after_small_deletion G b surplus budget M hs hb (fun x => (deg x).2) free room dense huge size X small
  refine ⟨t,tk,?_⟩
  convert cycle using 3 <;> ext <;> simp

end Erdos64.FixedOrdinaryGirth
