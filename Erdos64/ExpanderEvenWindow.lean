import Erdos64.ExpanderCycleExchange

namespace Erdos64.ExpanderExactCycles
open SimpleGraph Finset
open scoped Classical

/-- A packed sample with enough mixing steps closes to the prescribed even length. -/
theorem PackedClosingData.hasCycleLength {n D P B M : ℕ}
    {G : SimpleGraph (Fin n)} {S : Finset ℕ}
    (d : PackedClosingData G D P B 18 S)
    (dp : 0 < D) (cap : ∀ u,G.degree u ≤ D)
    (gcd : S.gcd id = 1 ∨ S.gcd id = 2) (evenP : Even P)
    (cut : M+1 ≤ d.L)
    (hit : ∀ t ≥ M, Nat.setGcd (S : Set ℕ) ∣ t →
      ∃ chosen : List ℕ, (∀ s ∈ chosen,s ∈ S) ∧ chosen.sum = t ∧ chosen.length ≤ t) :
    HasCycleLength G P := by
  classical
  have margin : P/10+2*d.L < P/2-7*d.L := d.margin
  have big : 2 ≤ d.target-2*d.L := by change 2 ≤ P/2-7*d.L-2*d.L; omega
  let seg := d.trimmedLeg dp cap
  obtain ⟨T,l,r,ls,rs,spec,bounds⟩ := d.sample_theta dp cap big seg
  obtain ⟨i,j,ne,even,_⟩ := exists_even_theta_pair T
  let C := (T.route i).append (T.route j).reverse
  have len : C.length = (T.route i).length+(T.route j).length := by simp [C]
  obtain ⟨lo,hi⟩ := bounds i j ne
  change 2*(P/2-7*d.L-2*d.L) ≤ _ at lo
  change _ ≤ 2*(P/2-7*d.L)+11*d.L at hi
  obtain ⟨k,hk⟩ := evenP
  obtain ⟨e,he⟩ := even
  let deficit := P-C.length
  have enough : M ≤ deficit := by dsimp [deficit]; omega
  have budget : deficit ≤ 18*(d.L+1) := by dsimp [deficit]; omega
  have exactLen : C.length+deficit = P := by dsimp [deficit]; omega
  have two : 2 ∣ deficit := ⟨k-e,by dsimp [deficit]; omega⟩
  have sg : Nat.setGcd (S : Set ℕ) ∣ S.gcd id :=
    Finset.dvd_gcd fun s hs ↦ Nat.setGcd_dvd_of_mem (s := (S : Set ℕ)) hs
  have dvd : Nat.setGcd (S : Set ℕ) ∣ deficit := sg.trans (gcd.elim
    (fun h ↦ h.symm ▸ one_dvd deficit) (fun h ↦ h.symm ▸ two))
  obtain ⟨chosen,mem,total,count⟩ := hit deficit enough dvd
  obtain ⟨roots,typed,sep⟩ := d.pair_cycle_occurrences T seg l r ls rs spec ne
  have available s : chosen.count s ≤ (repeatedRequests S (18*(d.L+1))).count s := by
    rw [repeatedRequests_count]
    by_cases hs : s ∈ S
    · rw [if_pos hs]; exact List.count_le_length.trans (count.trans budget)
    · have out : s ∉ chosen := fun hz ↦ hs (mem s hz)
      simp [List.count_eq_zero_of_not_mem out]
  have cycle := cycle_of_occurrence_counts C (T.pair_cycle ne) typed sep chosen available
  rw [total,exactLen] at cycle
  exact cycle

/-- The exact even cycle window of §6.19. -/
theorem exact_even_cycle_window {D m₀ : ℕ} {h η : ℝ} (hp : 0 < h) (ep : 0 < η) :
    ExactEvenCycleWindow D h η m₀ := by
  classical
  by_contra failure
  obtain ⟨S,_,gcd,pos,B,samples⟩ := missing_window_has_packed_data hp ep failure
  obtain ⟨N,hit⟩ := exists_increment_threshold (S : Set ℕ) pos
  obtain ⟨n,P,G,elig,evenP,missing,d,cut⟩ := samples 18 (N+1)
  have dg := elig.2.2.2.1
  have dp : 0 < D := by have := dg d.a; omega
  have cap (v) : G.degree v ≤ D := by
    rw [← card_neighborSet_eq_degree,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
    exact (dg v).2
  exact missing (d.hasCycleLength dp cap gcd evenP cut hit)

end Erdos64.ExpanderExactCycles

