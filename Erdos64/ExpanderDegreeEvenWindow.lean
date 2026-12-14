import Erdos64.ExpanderDegreeSampleTheta

namespace Erdos64.ExpanderDegreeMoments

open SimpleGraph ExpanderExactCycles Finset
open scoped Classical

private theorem degree_cutEdges_compl {V : Type*} (G : SimpleGraph V) (U : Set V) :
    cutEdges G Uᶜ = cutEdges G U := by
  have move (T : Set V) : cutEdges G T ⊆ cutEdges G Tᶜ := by
    rintro e ⟨edge,u,hu,v,hv,rfl⟩
    exact ⟨edge,v,hv,u,by simpa using hu,Sym2.eq_swap⟩
  exact le_antisymm (by simpa only [compl_compl] using move Uᶜ) (move U)

/-- The small-volume-side convention in the proof is equivalent to using
the minimum of the two side volumes for every cut. -/
theorem degree_volume_conductance_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) :
    (∀ T : Finset V, 2*setVolume G T ≤ setVolume G univ →
      h*(setVolume G T : ℝ) ≤ (cutEdges G (T : Set V)).ncard) ↔
    ∀ T : Finset V, h*(min (setVolume G T) (setVolume G Tᶜ) : ℕ) ≤
      (cutEdges G (T : Set V)).ncard := by
  have partition (T : Finset V) : setVolume G T + setVolume G Tᶜ = setVolume G univ :=
    sum_add_sum_compl T (fun u ↦ G.degree u)
  constructor
  · intro small T
    by_cases first : setVolume G T ≤ setVolume G Tᶜ
    · rw [min_eq_left first]
      exact small T (by have := partition T; omega)
    · rw [min_eq_right (le_of_not_ge first)]
      have h₂ := small Tᶜ (by have := partition T; omega)
      rwa [Finset.coe_compl,degree_cutEdges_compl] at h₂
  · intro minimum T small
    have order : setVolume G T ≤ setVolume G Tᶜ := by have := partition T; omega
    simpa only [min_eq_left order] using minimum T

/-- For fixed degree moment, volume conductance and short-cycle density
parameters, every sufficiently large eligible graph has every even cycle
length in the window with endpoints `C * log n` and `c / ‖π‖₂`. -/
theorem exact_degree_even_cycle_window {α A h η : ℝ} {m₀ : ℕ}
    (ha : 0 < α) (hl : α ≤ 1) (hp : 0 < h) (he : 0 < η) :
    ExactDegreeEvenCycleWindow α A h η m₀ := by
  by_contra failure
  obtain ⟨S,_,gcd,pos,B,D,samples⟩ := missing_degree_window_has_packed_data ha hl hp he failure
  obtain ⟨N,hit⟩ := exists_increment_threshold (S : Set ℕ) pos
  obtain ⟨n,P,G,_,evenP,missing,d,cut⟩ := samples 18 (N+1)
  have margin : P/10+2*d.L < P/2-7*d.L := d.margin
  have big : 2 ≤ d.target-2*d.L := by change 2 ≤ P/2-7*d.L-2*d.L; omega
  let seg := d.trimmedLeg
  obtain ⟨T,l,r,ls,rs,spec,bounds⟩ := d.sample_theta big seg
  obtain ⟨i,j,ne,even,_⟩ := exists_even_theta_pair T
  let C := (T.route i).append (T.route j).reverse
  have len : C.length = (T.route i).length+(T.route j).length := by simp [C]
  obtain ⟨lo,hi⟩ := bounds i j ne
  change 2*(P/2-7*d.L-2*d.L) ≤ _ at lo
  change _ ≤ 2*(P/2-7*d.L)+11*d.L at hi
  obtain ⟨k,hk⟩ := evenP
  obtain ⟨e,he⟩ := even
  let deficit := P-C.length
  have enough : N ≤ deficit := by dsimp [deficit]; omega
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
    · rw [if_pos hs]
      exact List.count_le_length.trans (count.trans budget)
    · have out : s ∉ chosen := fun hz ↦ hs (mem s hz)
      simp [List.count_eq_zero_of_not_mem out,hs]
  have cycle := cycle_of_occurrence_counts C (T.pair_cycle ne) typed sep chosen available
  rw [total,exactLen] at cycle
  exact missing cycle

end Erdos64.ExpanderDegreeMoments
