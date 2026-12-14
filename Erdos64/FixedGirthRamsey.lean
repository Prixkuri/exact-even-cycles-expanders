import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

namespace Erdos64.FixedOrdinaryGirth

private def HomogeneousBound (C : Type*) (r m N : ℕ) : Prop :=
  ∀ (S : Finset ℕ), N ≤ S.card → ∀ color : Finset ℕ → C,
    ∃ T ⊆ S, T.card = m ∧ ∃ c : C, ∀ U ⊆ T, U.card = r → color U = c

/-- Thin successive tails so that every (r+1)-set has a vertex whose
label determines the color of that set. -/
private theorem thin_links {C : Type*} [Nonempty C] {r : ℕ}
    (lower : ∀ m, ∃ N, HomogeneousBound C r m N) (m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card → ∀ color : Finset ℕ → C,
      ∃ T ⊆ S, T.card = m ∧ ∃ f : ℕ → C,
        ∀ U ⊆ T, U.card = r+1 → ∃ x ∈ U, color U = f x := by
  classical
  induction m with
  | zero =>
    refine ⟨0,fun S _ color => ⟨∅,Finset.empty_subset _,rfl,fun _ => Classical.arbitrary C,?_⟩⟩
    intro U sub size
    obtain rfl := Finset.subset_empty.mp sub
    simp at size
  | succ m ih =>
    obtain ⟨n,tail⟩ := ih
    obtain ⟨N,shrink⟩ := lower n
    refine ⟨N+1,?_⟩
    intro S size color
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have erased := Finset.card_erase_add_one hx
    obtain ⟨B,subB,countB,c,mono⟩ := shrink (S.erase x) (by omega) (fun U => color (insert x U))
    obtain ⟨T,subT,countT,f,labels⟩ := tail B countB.ge color
    have fresh : x ∉ T := fun hit => Finset.notMem_erase _ _ (subB (subT hit))
    refine ⟨insert x T,Finset.insert_subset hx (subT.trans (subB.trans (Finset.erase_subset ..))),
      by simp [fresh,countT],Function.update f x c,?_⟩
    intro U sub sizeU
    by_cases hit : x ∈ U
    · refine ⟨x,hit,?_⟩
      have subset : U.erase x ⊆ B := by
        intro y hy
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
        exact subT ((Finset.mem_insert.mp (sub mem)).resolve_left ne)
      have card := Finset.card_erase_add_one hit
      simpa [hit] using mono (U.erase x) subset (by omega)
    · have subset : U ⊆ T := by
        intro y hy
        exact (Finset.mem_insert.mp (sub hy)).resolve_left (fun eq => hit (eq ▸ hy))
      obtain ⟨y,hy,eq⟩ := labels U subset sizeU
      exact ⟨y,hy,by rwa [Function.update_of_ne (show y ≠ x from fun e => hit (e ▸ hy))]⟩

private theorem homogeneous_bound (C : Type*) [Fintype C] [Nonempty C] (r m : ℕ) :
    ∃ N, HomogeneousBound C r m N := by
  classical
  induction r generalizing m with
  | zero =>
    refine ⟨m,?_⟩
    intro S size color
    obtain ⟨T,sub,count⟩ := Finset.exists_subset_card_eq size
    exact ⟨T,sub,count,color ∅,fun U _ h => by rw [Finset.card_eq_zero.mp h]⟩
  | succ r ih =>
    obtain ⟨N,thin⟩ := thin_links ih (Fintype.card C*m)
    refine ⟨N,?_⟩
    intro S size color
    obtain ⟨T,sub,count,f,labels⟩ := thin S size color
    obtain ⟨c,_,many⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := T) (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
      (show Finset.univ.card*m ≤ T.card by simpa using count.ge)
    obtain ⟨A,inFiber,card⟩ := Finset.exists_subset_card_eq many
    have inT := inFiber.trans (Finset.filter_subset ..)
    refine ⟨A,inT.trans sub,card,c,?_⟩
    intro U inside h
    obtain ⟨x,hx,eq⟩ := labels U (inside.trans inT) h
    exact eq.trans (Finset.mem_filter.mp (inFiber (inside hx))).2

/-- A fixed number of centers suffices for both colorings used in
Section V. Triple colors record the three turn residues in sorted order. -/
theorem eight_homogeneous_centers :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (pair : Finset ℕ → Fin 4) (triple : Finset ℕ → Fin 3 → Fin 4),
      ∃ T ⊆ S, T.card = 8 ∧ ∃ d c,
        (∀ U ⊆ T, U.card = 2 → pair U = d) ∧
        (∀ U ⊆ T, U.card = 3 → triple U = c) := by
  obtain ⟨m,pairs⟩ := homogeneous_bound (Fin 4) 2 8
  obtain ⟨N,triples⟩ := homogeneous_bound (Fin 3 → Fin 4) 3 m
  refine ⟨N,?_⟩
  intro S size pair triple
  obtain ⟨A,sub,count,c,ct⟩ := triples S size triple
  obtain ⟨T,inside,eight,d,cp⟩ := pairs A count.ge pair
  exact ⟨T,inside.trans sub,eight,d,c,cp,fun U h => ct U (h.trans inside)⟩

private noncomputable def sortedColor {r : ℕ} {C : Type*} [Inhabited C]
    (f : (Fin r ↪o ℕ) → C) (U : Finset ℕ) : C :=
  if h : U.card = r then f (U.orderEmbOfFin h) else default

private theorem sortedColor_image {r : ℕ} {C : Type*} [Inhabited C]
    (f : (Fin r ↪o ℕ) → C) (a : Fin r ↪o ℕ) :
    sortedColor f (Finset.univ.map a.toEmbedding) = f a := by
  let U := Finset.univ.map a.toEmbedding
  have count : U.card = r := by simp [U]
  have mem (i) : a i ∈ U := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  change sortedColor f U = f a
  rw [sortedColor,dif_pos count,← Finset.orderEmbOfFin_unique' count mem]

/-- Ordered indices allow the two extreme coordinates of the triple
color to refer to the smallest and largest centers in every turn. -/
theorem ordered_homogeneous_centers :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (pair : (Fin 2 ↪o ℕ) → Fin 4) (triple : (Fin 3 ↪o ℕ) → Fin 3 → Fin 4),
      ∃ e : Fin 8 ↪o ℕ, (∀ i, e i ∈ S) ∧ ∃ d c,
        (∀ a : Fin 2 ↪o Fin 8, pair (a.trans e) = d) ∧
        (∀ a : Fin 3 ↪o Fin 8, triple (a.trans e) = c) := by
  obtain ⟨N,ramsey⟩ := eight_homogeneous_centers
  refine ⟨N,?_⟩
  intro S size pair triple
  obtain ⟨T,sub,eight,d,c,pairs,triples⟩ := ramsey S size (sortedColor pair) (sortedColor triple)
  let e := T.orderEmbOfFin eight
  have inside {r : ℕ} (a : Fin r ↪o Fin 8) : Finset.univ.map (a.trans e).toEmbedding ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact T.orderEmbOfFin_mem eight (a i)
  refine ⟨e,fun i => sub (T.orderEmbOfFin_mem eight i),d,c,?_,?_⟩
  · intro a
    rw [← sortedColor_image pair (a.trans e)]
    exact pairs _ (inside a) (by simp)
  · intro a
    rw [← sortedColor_image triple (a.trans e)]
    exact triples _ (inside a) (by simp)

end Erdos64.FixedOrdinaryGirth
