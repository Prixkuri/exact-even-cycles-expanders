import Erdos64.ForbiddenDistancePeeling
import Erdos64.ApexSeriesParallel

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- An S-to-S path, recorded by its nonempty interior and two distinct
attachments. Keeping the interior walk also covers a two-edge path. -/
def RouteInterior (S : Finset V) (t : ℕ) (U : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ x y, ∃ p : G.Walk x y,
    G.Adj a x ∧ G.Adj b y ∧ p.IsPath ∧ p.length+2 = t ∧
    p.support.toFinset = U ∧ Disjoint U S

structure RoutePacking (S : Finset V) (t : ℕ) where
  family : Finset (Finset V)
  realizes : ∀ U ∈ family, RouteInterior G S t U
  apart : (family : Set (Finset V)).PairwiseDisjoint id
  hits : ∀ U, RouteInterior G S t U → ∃ v ∈ U, v ∈ family.biUnion id

omit [Fintype V] in
theorem RouteInterior.card {S U : Finset V} {t : ℕ} (h : RouteInterior G S t U) :
    U.card+1 = t := by
  obtain ⟨_,_,_,_,_,_,_,p,_,_,path,len,rfl,_⟩ := h
  rw [List.toFinset_card_of_nodup path.support_nodup,Walk.length_support]
  omega

theorem exists_route_packing (S : Finset V) (t : ℕ) : Nonempty (RoutePacking G S t) := by
  classical
  let ok (P : Finset (Finset V)) := (∀ U ∈ P, RouteInterior G S t U) ∧
    (P : Set (Finset V)).PairwiseDisjoint id
  let choices := Finset.univ.filter ok
  have empty : ∅ ∈ choices := by simp [choices,ok]
  obtain ⟨P,hP,maximal⟩ := choices.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨good,apart⟩ := (show ok P from (Finset.mem_filter.mp hP).2)
  refine ⟨⟨P,good,apart,?_⟩⟩
  intro U route
  by_contra! miss
  have dis (W) (hw : W ∈ P) : Disjoint U W := Finset.disjoint_left.mpr
    (fun v hv h => miss v hv (Finset.mem_biUnion.mpr ⟨W,hw,h⟩))
  have fresh : U ∉ P := by
    intro hu
    obtain ⟨_,_,_,_,_,x,_,p,_,_,_,_,eq,_⟩ := route
    have mem : x ∈ U := eq ▸ List.mem_toFinset.mpr p.start_mem_support
    exact Finset.disjoint_left.mp (dis U hu) mem mem
  have add : insert U P ∈ choices := by
    apply Finset.mem_filter.mpr ⟨by simp,?_⟩
    constructor
    · intro W hw
      rcases Finset.mem_insert.mp hw with rfl|h
      · exact route
      · exact good _ h
    · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert_of_notMem (by simpa using fresh)]
      exact ⟨apart,fun W h => dis W h⟩
  have := maximal _ add
  simp [fresh] at this

omit [Fintype V] in
theorem RoutePacking.union_bound {S : Finset V} {t : ℕ} (P : RoutePacking G S t) :
    (P.family.biUnion id).card ≤ P.family.card*(t-1) := by
  calc
    _ ≤ ∑ U ∈ P.family, U.card := Finset.card_biUnion_le
    _ = _ := by
      rw [Finset.sum_congr rfl (fun U h => show U.card = t-1 by
        have := RouteInterior.card G (P.realizes U h); omega)]
      simp

omit [Fintype V] in
/-- A maximal family at each length blocks a new path between different
attachments. Equal attachments close that same path to a power cycle. -/
theorem forbidden_after_route_packing (S A : Finset V) (sub : S ⊆ A)
    (avoid : ¬ HasPowerCycle G) (q : ℕ)
    (P : ∀ i : Fin q, RoutePacking G S (2^(i.val+1)))
    (covered : ∀ i, (P i).family.biUnion id ⊆ A)
    (M : Finset ↥((↑A : Set V)ᶜ)) (marked : ∀ x ∈ M, ∃ a ∈ S, G.Adj a x.val)
    (i : ℕ) (hi : i+1 < q) {x y : ↥((↑A : Set V)ᶜ)} (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y)
    (p : (G.induce (↑A : Set V)ᶜ).Walk x y) (path : p.IsPath) : p.length+2 ≠ 2^(i+2) := by
  intro len
  obtain ⟨a,ha,ax⟩ := marked x hx
  obtain ⟨b,hb,by'⟩ := marked y hy
  let e := Embedding.induce (G := G) (↑A : Set V)ᶜ
  let w := p.map e.toHom
  have simple : w.IsPath := Walk.map_isPath_of_injective e.injective path
  have off (v) (h : v ∈ w.support) : v ∉ A := by
    rw [show w.support = p.support.map Subtype.val from Walk.support_map ..] at h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact z.property
  have length : w.length+2 = 2^(i+2) := by simpa [w] using len
  by_cases same : a = b
  · subst b
    have pos : 1 ≤ w.length := by
      have neq : e x ≠ e y := e.injective.ne ne
      exact Nat.one_le_iff_ne_zero.mpr (fun zero => neq (w.eq_of_length_eq_zero zero))
    exact avoid ⟨i+2,by omega,length ▸ ApexSeriesParallel.cycle_of_apex_path w simple
      (fun h => off a h (sub ha)) ax by' pos⟩
  · let j : Fin q := ⟨i+1,hi⟩
    have route : RouteInterior G S (2^(j.val+1)) w.support.toFinset :=
      ⟨a,ha,b,hb,same,e x,e y,w,ax,by',simple,length,rfl,Finset.disjoint_left.mpr
        (fun v h hs => off v (List.mem_toFinset.mp h) (sub hs))⟩
    obtain ⟨v,h,hit⟩ := (P j).hits _ route
    exact off _ (List.mem_toFinset.mp h) (covered j hit)

end Erdos64.FixedOrdinaryGirth
