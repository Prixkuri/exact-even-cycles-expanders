import Erdos64.FixedGirthChainFamily

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k R : ℕ}

/-- Connect a live root to a target center. The connector stops at its
first contact in the center. The root path is restored inside its own
terminal reservoir only, with no travel inside the center. -/
theorem attach_root_to_center (E : ChainEnd G k R) (T H Z Y : Finset V)
    (b j h : ℕ) (K : ℝ) (hb : 0 < b) (hK : 1 ≤ K) (non : H.Nonempty)
    (large : 2000*K*b ≤ scale H.card) (smallCost : (Z.card : ℝ) ≤ K*(scale H.card)^12)
    (totalCost : ((Z ∪ Y).card : ℝ) ≤ K*(scale H.card)^40)
    (target : (scale H.card)^44 ≤ (2:ℝ)^j) (size : (scale H.card)^40 ≤ k)
    (tc : k ≤ T.card) (subE : E.verts ⊆ H) (subT : T ⊆ H)
    (dis : Disjoint E.verts T)
    (remote : ∀ S ∈ ([E.verts,T] : List (Finset V)),
      Disjoint (regionBall G (H \ Z) S (1000*b*j*(j+2))) Y)
    (localExp : ∀ S ⊆ H, S.Nonempty → S.card < 2^j →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (globalExp : ∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (depth : H.card < 2*2^h) :
    ∃ v ∈ T, ∃ p : G.Walk E.root.val v, p.IsPath ∧
      p.length ≤ 2*(1000*b*j*(j+2)+h*⌈200*(b:ℝ)*(scale H.card)^2⌉₊)+2*R ∧
      (∀ x ∈ p.support, x ∈ T → x = v) ∧
      ∀ x ∈ p.support, x ∈ E.verts ∨ x ∈ H \ (Z ∪ Y) := by
  obtain ⟨a,v,ha,hv,q,hq,len,interior⟩ := polynomial_reservoir_connector G H Z Y E.verts T
    b j h K hb hK non large smallCost totalCost target (by
      intro S mem
      refine ⟨?_,?_,remote S mem⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl <;> assumption
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · rwa [E.size]
        · exact size.trans (by exact_mod_cast tc)) localExp globalExp depth
  let D := H \ (Z ∪ Y)
  let e := Embedding.induce (G := G) (D : Set V)
  let Q := q.map e.toHom
  have contact {x} (hx : x ∈ Q.support) :
      x ∈ D ∧ (x ∈ E.verts → x = a.val) ∧ (x ∈ T → x = v.val) := by
    rw [show Q.support = q.support.map Subtype.val from Walk.support_map ..] at hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    refine ⟨w.property,?_⟩
    obtain ⟨i,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    by_cases zero : i = 0
    · have ew : w = a := by simpa [zero] using eq.symm
      rw [ew]; exact ⟨fun _ => rfl,fun t => (Finset.disjoint_left.mp dis ha t).elim⟩
    by_cases last : i = q.length
    · have ew : w = v := by simpa [last] using eq.symm
      rw [ew]; exact ⟨fun t => (Finset.disjoint_left.mp dis t hv).elim,fun _ => rfl⟩
    have off := interior i (by omega) (by omega)
    rw [eq] at off
    exact ⟨fun h => (off.1 h).elim,fun h => (off.2 h).elim⟩
  obtain ⟨r,hr,rl⟩ := E.reach ⟨a.val,ha⟩
  let f := Embedding.induce (G := G) (E.verts : Set V)
  let L := r.map f.toHom
  have inside {x} (hx : x ∈ L.support) : x ∈ E.verts := by
    rw [show L.support = r.support.map Subtype.val from Walk.support_map ..] at hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact w.property
  refine ⟨v.val,hv,L.append Q,HighEvenGirth.append_paths L Q ((Walk.map_isPath_iff_of_injective f.injective).mpr hr)
    ((Walk.map_isPath_iff_of_injective e.injective).mpr hq) (fun x hl hq => (contact hq).2.1 (inside hl)),?_,?_,?_⟩
  · simp only [L,Q,Walk.length_append,Walk.length_map]; omega
  · intro x hx ht
    rcases (Walk.mem_support_append_iff ..).mp hx with left|right
    · exact (Finset.disjoint_left.mp dis (inside left) ht).elim
    · exact (contact right).2.2 ht
  · intro x hx
    exact ((Walk.mem_support_append_iff ..).mp hx).imp (fun hit => inside hit) (fun hit => (contact hit).1)

end Erdos64.FixedOrdinaryGirth
