import Erdos64.FixedGirthDeepRoutes
import Erdos64.FixedGirthReservoirs

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical

private theorem reindex_anchor {V : Type*} {G : SimpleGraph V} {H A : Finset V}
    {k R l t l' t' M : ℕ} (el : l = l') (et : t = t') :
    (∃ B : ReservoirPair G H k R l t M, B.right.val ∈ A) →
    ∃ B : ReservoirPair G H k R l' t' M, B.right.val ∈ A := by
  cases el; cases et; exact id

/-- Assemble Section IV directly from two marked exits and their
complementary arcs in the preceding layer. The cubic seed volumes and
the separation of the two roots are consequences of the collar and
girth conditions. -/
theorem anchored_pair_of_layer_arcs (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Finset V) {o a w v z : ↥D}
      (c : (G.induce (D : Set V)).Walk o o) (P Q : (G.induce (D : Set V)).Walk a w)
      (ℓ h m R k : ℕ),
      let j := Nat.clog 2 ((ℓ+2)^3)
      let p := (500*b+1)^2+1000*b*j*(j+2)+1
      c.IsCycle → a ∈ c.support → w ∈ c.support → a ≠ w →
      G.Adj a.val v.val → v ∉ c.support → G.Adj w.val z.val → z ∉ c.support →
      P.IsPath → Q.IsPath → P.support ⊆ c.support → Q.support ⊆ c.support →
      2 ≤ Q.length → 2*Q.length ≤ c.length →
      g ≤ ℓ → c.length+1+p ≤ 3*ℓ → 0 < k → k ≤ 2^h →
      p+1000*b*h*(h+2) ≤ R → (c.length+1)*(b+1)^(4*R) < 2^m →
      2*p+c.length/2 < (G.induce (D : Set V)).girth →
      (∀ x ∈ c.support, regionBall G Finset.univ {x.val} (2*p) ⊆ D) →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card < 2^(max j (max m h)) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
      ∃ B : ReservoirPair G Finset.univ k R Q.length P.length (p+1000*b*m*(m+2)),
        B.right.val ∈ c.support.toFinset.image Subtype.val := by
  obtain ⟨g,build⟩ := anchored_pair_of_seeds b
  refine ⟨g,?_⟩
  intro V _ _ G _ D o a w v z c P Q ℓ h m R k j p hc ha hw ne av vo wz zo hp hq sp sq qlong qshort big init pos target time pass short collar degrees expand
  let circle := c.support.toFinset.image Subtype.val
  let Y := circle \ {a.val,w.val}
  let E := Finset.univ \ Y
  have card : circle.card ≤ c.length+1 := Finset.card_image_le.trans
    ((List.toFinset_card_le _).trans (by rw [Walk.length_support]))
  have kept (x) (hx : x ∈ E) (hit : x ∈ circle) : x = a.val ∨ x = w.val := by
    have h := (Finset.mem_sdiff.mp hx).2
    by_cases left : x = a.val
    · exact Or.inl left
    · exact Or.inr (by simpa [Y,hit,left] using h)
  have memA : a.val ∈ E := by simp [E,Y]
  have memW : w.val ∈ E := by simp [E,Y]
  let A : ↥E := ⟨a.val,memA⟩
  let W : ↥E := ⟨w.val,memW⟩
  have seed (x y : ↥D) (hx : x ∈ c.support) (hy : y ∉ c.support)
      (xy : G.Adj x.val y.val) (root : x.val ∈ E) :
      (ℓ+2)^3 ≤ (regionBall G E {x.val} p).card := by
    have same : (c.rotate hx).support.toFinset = c.support.toFinset := by
      ext t
      simp only [List.mem_toFinset,← Walk.mem_verts_toSubgraph,Walk.toSubgraph_rotate]
    have len : (c.rotate hx).length = c.length := by
      rw [Walk.rotate,Walk.length_append,add_comm,← Walk.length_append,Walk.take_spec]
    refine seed_from_layer_exit G D E (c.rotate hx) (hc.rotate hx) xy ?_ root ?_ ℓ b ?_ ?_ ?_ ?_
    · exact fun hit => hy (List.mem_toFinset.mp (same ▸ List.mem_toFinset.mpr hit))
    · intro t out
      have h : t.val ∉ circle := by
        intro hit
        obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp hit
        exact out (List.mem_toFinset.mp (same.symm ▸ (Subtype.ext eq ▸ hs)))
      simp [E,Y,h]
    · rw [len]; dsimp [p,j] at short ⊢; omega
    · intro t ht
      let t' : ↥(Finset.univ : Finset V) := ⟨t,Finset.mem_univ _⟩
      obtain ⟨s,sy,q,qlen⟩ := walk_to_regionBall G Finset.univ {y.val} p t' ht
      have sy' := Finset.mem_singleton.mp sy
      let x' : ↥(Finset.univ : Finset V) := ⟨x.val,Finset.mem_univ _⟩
      have edge : (G.induce ((Finset.univ : Finset V) : Set V)).Adj x' s := by
        change G.Adj x.val s.val; rwa [sy']
      have reach := regionBall_follow_walk G Finset.univ {x.val} (q.cons edge) 0
        (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩)
      apply collar x hx
      apply regionBall_mono G _ _ _ reach
      rw [Walk.length_cons,zero_add]; dsimp [p] at *; omega
    · exact fun t => (degrees t).1
    · exact fun S non small => expand S non (small.trans_le
        (Nat.pow_le_pow_right (by decide) (le_max_left j (max m h))))
  let e := Embedding.induce (G := G) (D : Set V)
  have onArc {path : (G.induce (D : Set V)).Walk a w} (onC : path.support ⊆ c.support) :
      ∀ t ∈ (path.map e.toHom).support, t ∈ circle := by
    intro t ht
    rw [Walk.support_map] at ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact Finset.mem_image.mpr ⟨s,List.mem_toFinset.mpr (onC hs),rfl⟩
  have cut : ∃ t ∈ Q.support, t.val ∉ E := by
    let t := Q.getVert 1
    have ht := Q.getVert_mem_support 1
    refine ⟨t,ht,fun allowed => ?_⟩
    rcases kept _ allowed (Finset.mem_image.mpr ⟨t,List.mem_toFinset.mpr (sq ht),rfl⟩) with left|right
    · have eq : Q.getVert 1 = Q.getVert 0 := by simpa [t] using (Subtype.ext left : t = a)
      have := hq.getVert_injOn (x₁ := 1) (x₂ := 0) (by change 1 ≤ _; omega) (by simp) eq
      omega
    · have eq : Q.getVert 1 = Q.getVert Q.length := by simpa [t] using (Subtype.ext right : t = w)
      have := hq.getVert_injOn (x₁ := 1) (x₂ := Q.length) (by change 1 ≤ _; omega) (by simp) eq
      omega
  have far := separated_roots_of_deleted_arc G D E (u := A) (v := W) a.property w.property
    Q hq cut p (by omega) (collar a ha)
  have result := build G Finset.univ Y circle A W ℓ p h m R k (Q.map e.toHom) (P.map e.toHom)
    big ((Nat.add_le_add_right ((Finset.card_le_card (Finset.sdiff_subset : Y ⊆ circle)).trans card) p).trans init)
    pos target time ((Nat.mul_le_mul_right _ card).trans_lt pass) (fun x => (degrees x).2)
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl|h'
      · exact seed a v ha vo av memA
      · obtain rfl := Finset.mem_singleton.mp h'; exact seed w z hw zo wz memW)
    (fun S _ non small => expand S non (small.trans_le
      (Nat.pow_le_pow_right (by decide) (le_max_right j (max m h)))))
    (fun same => ne (Subtype.ext (congrArg (fun t : ↥E => t.val) same))) far (Finset.subset_univ _)
    kept ((Walk.map_isPath_iff_of_injective e.injective).mpr hq)
    ((Walk.map_isPath_iff_of_injective e.injective).mpr hp) (onArc sq) (onArc sp)
  exact reindex_anchor (Walk.length_map ..) (Walk.length_map ..) result

theorem reservoir_pair_of_layer_arcs (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Finset V) {o a w v z : ↥D}
      (c : (G.induce (D : Set V)).Walk o o) (P Q : (G.induce (D : Set V)).Walk a w)
      (ℓ h m R k : ℕ),
      let j := Nat.clog 2 ((ℓ+2)^3)
      let p := (500*b+1)^2+1000*b*j*(j+2)+1
      c.IsCycle → a ∈ c.support → w ∈ c.support → a ≠ w →
      G.Adj a.val v.val → v ∉ c.support → G.Adj w.val z.val → z ∉ c.support →
      P.IsPath → Q.IsPath → P.support ⊆ c.support → Q.support ⊆ c.support →
      2 ≤ Q.length → 2*Q.length ≤ c.length →
      g ≤ ℓ → c.length+1+p ≤ 3*ℓ → 0 < k → k ≤ 2^h →
      p+1000*b*h*(h+2) ≤ R → (c.length+1)*(b+1)^(4*R) < 2^m →
      2*p+c.length/2 < (G.induce (D : Set V)).girth →
      (∀ x ∈ c.support, regionBall G Finset.univ {x.val} (2*p) ⊆ D) →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card < 2^(max j (max m h)) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
      Nonempty (ReservoirPair G Finset.univ k R Q.length P.length (p+1000*b*m*(m+2))) := by
  obtain ⟨g,build⟩ := anchored_pair_of_layer_arcs b
  refine ⟨g,?_⟩
  intro V _ _ G _ D o a w v z c P Q ℓ h m R k j p hc ha hw ne av vo wz zo hp hq sp sq qlong qshort big init pos target time pass short collar degrees expand
  obtain ⟨B,_⟩ := build G D c P Q ℓ h m R k hc ha hw ne av vo wz zo hp hq sp sq qlong qshort big init pos target time pass short collar degrees expand
  exact ⟨B⟩

/-- From a shortest cycle in E, with its collar in the preceding layer
D, construct a pair of reservoirs with an adjustable length difference.
All exits, arcs, protected-cycle deletions and seed balls are selected
inside the proof. -/
theorem anchored_pair_of_marked_layer (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (E D : Finset V) (_ : E ⊆ D) {o : ↥E} (c : (G.induce (E : Set V)).Walk o o)
      (ℓ h m R k : ℕ),
      let j := Nat.clog 2 ((ℓ+2)^3)
      let p := (500*b+1)^2+1000*b*j*(j+2)+1
      c.IsCycle → c.length = (G.induce (E : Set V)).girth → 8 ≤ c.length →
      (∀ {u : V} (t : G.Walk u u) [NeZero t.length], t.IsCycle → 6 ≤ t.length →
        ∃ B : Finset (ZMod t.length), (∀ x ∈ B, 3 ≤ G.degree (t.getVert x.val)) ∧
          49*t.length ≤ 100*B.card ∧ ∀ x : ZMod t.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
      g ≤ ℓ → c.length+1+p ≤ 3*ℓ → 0 < k → k ≤ 2^h →
      p+1000*b*h*(h+2) ≤ R → (c.length+1)*(b+1)^(4*R) < 2^m →
      2*p+c.length/2 < (G.induce (D : Set V)).girth →
      (∀ x ∈ E, regionBall G Finset.univ {x} (2*p) ⊆ D) →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card < 2^(max j (max m h)) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
      ∃ l d, (d = 1 ∨ d = 2 ∨ d = 4) ∧ 2*l+d = c.length ∧
        ∃ B : ReservoirPair G Finset.univ k R l (l+d) (p+1000*b*m*(m+2)),
          B.right.val ∈ c.support.toFinset.image Subtype.val := by
  obtain ⟨g,build⟩ := anchored_pair_of_layer_arcs b
  refine ⟨g,?_⟩
  intro V _ _ G _ E D sub o c ℓ h m R k j p cycle shortest long marks big init pos target time pass short collar degrees expand
  obtain ⟨a,w,ne,ha,hw,⟨v,av,vo⟩,⟨z,wz,zo⟩,P,Q,hp,hq,sp,sq,total,gap⟩ :=
    deeper_layer_marked_routes G marks E c cycle shortest (by omega)
  let i : G.induce (E : Set V) ↪g G.induce (D : Set V) :=
    { toFun := fun x => ⟨x.val,sub x.property⟩
      inj' := fun _ _ eq => Subtype.ext (congrArg (fun t : ↥D => t.val) eq)
      map_rel_iff' := Iff.rfl }
  have mem {x : ↥E} {y : V} (edge : G.Adj x.val y) : y ∈ D := by
    apply collar _ x.property
    apply regionBall_mono G _ _ (show 1 ≤ 2*p by dsimp [p]; omega)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    simp [regionBall,edge,edge.ne.symm]
  let C := c.map i.toHom
  have len : C.length = c.length := Walk.length_map ..
  have onC {v : ↥E} (hv : v ∈ c.support) : i v ∈ C.support := by
    rw [show C.support = c.support.map i from Walk.support_map ..]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  have projected (x : ↥D) (hx : x ∈ C.support) : x.val ∈ c.support.toFinset.image Subtype.val := by
    rw [show C.support = c.support.map i from Walk.support_map ..] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_image.mpr ⟨t,List.mem_toFinset.mpr ht,rfl⟩
  have incl {q : (G.induce (E : Set V)).Walk a w} (hq : q.support ⊆ c.support) :
      (q.map i.toHom).support ⊆ C.support := by
    rw [Walk.support_map]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact onC (hq hy)
  let v' : ↥D := ⟨v,mem av⟩
  let z' : ↥D := ⟨z,mem wz⟩
  have res := build G D C (P.map i.toHom) (Q.map i.toHom) ℓ h m R k (cycle.map i.injective)
    (onC ha) (onC hw) (fun h => ne (i.injective h)) (v := v') (z := z') av
    (fun hit => vo (projected v' hit)) wz (fun hit => zo (projected z' hit))
    ((Walk.map_isPath_iff_of_injective i.injective).mpr hp) ((Walk.map_isPath_iff_of_injective i.injective).mpr hq)
    (incl sp) (incl sq) (by rw [Walk.length_map]; omega) (by rw [Walk.length_map,len]; omega)
    big (by rwa [len]) pos target time (by rwa [len]) (by rwa [len])
    (fun x hx => by
      obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp (projected x hx)
      exact eq ▸ collar s.val s.property) degrees expand
  have lifted := reindex_anchor (Walk.length_map i.toHom Q) (Walk.length_map i.toHom P) res
  refine ⟨Q.length,P.length-Q.length,by omega,by omega,?_⟩
  rw [show Q.length+(P.length-Q.length) = P.length by omega]
  obtain ⟨B,anchor⟩ := lifted
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp anchor
  exact ⟨B,eq ▸ projected v (List.mem_toFinset.mp hv)⟩

theorem reservoir_pair_of_marked_layer (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (E D : Finset V) (_ : E ⊆ D) {o : ↥E} (c : (G.induce (E : Set V)).Walk o o)
      (ℓ h m R k : ℕ),
      let j := Nat.clog 2 ((ℓ+2)^3)
      let p := (500*b+1)^2+1000*b*j*(j+2)+1
      c.IsCycle → c.length = (G.induce (E : Set V)).girth → 8 ≤ c.length →
      (∀ {u : V} (t : G.Walk u u) [NeZero t.length], t.IsCycle → 6 ≤ t.length →
        ∃ B : Finset (ZMod t.length), (∀ x ∈ B, 3 ≤ G.degree (t.getVert x.val)) ∧
          49*t.length ≤ 100*B.card ∧ ∀ x : ZMod t.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
      g ≤ ℓ → c.length+1+p ≤ 3*ℓ → 0 < k → k ≤ 2^h →
      p+1000*b*h*(h+2) ≤ R → (c.length+1)*(b+1)^(4*R) < 2^m →
      2*p+c.length/2 < (G.induce (D : Set V)).girth →
      (∀ x ∈ E, regionBall G Finset.univ {x} (2*p) ⊆ D) →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card < 2^(max j (max m h)) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
      ∃ l d, (d = 1 ∨ d = 2 ∨ d = 4) ∧ 2*l+d = c.length ∧
        Nonempty (ReservoirPair G Finset.univ k R l (l+d) (p+1000*b*m*(m+2))) := by
  obtain ⟨g,build⟩ := anchored_pair_of_marked_layer b
  refine ⟨g,?_⟩
  intro V _ _ G _ E D sub o c ℓ h m R k j p cycle shortest long marks big init pos target time pass short collar degrees expand
  obtain ⟨l,d,gap,length,B,_⟩ := build G E D sub c ℓ h m R k cycle shortest long marks big init pos target time pass short collar degrees expand
  exact ⟨l,d,gap,length,⟨B⟩⟩

/-- Taking the extracted H as the new vertex type preserves the two
expansion estimates exactly, including their size cutoff. -/
theorem expansion_inside_extracted_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (b T : ℕ)
    (large : ∀ S ⊆ H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors G H S).card : ℝ)*b)
    (small : ∀ S ⊆ H, S.Nonempty → S.card ≤ T →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card < ((outsideNeighbors G H S).card : ℝ)*b) :
    let J := G.induce (H : Set V)
    (∀ S : Finset ↥H, S.Nonempty → 2*S.card ≤ H.card →
      (1/100 : ℝ)/(scale H.card)^2*S.card ≤ ((outsideNeighbors J Finset.univ S).card : ℝ)*b) ∧
    ∀ S : Finset ↥H, S.Nonempty → S.card ≤ T →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card < ((outsideNeighbors J Finset.univ S).card : ℝ)*b := by
  classical
  intro J
  have imageSub (S : Finset ↥H) : S.image Subtype.val ⊆ H := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact v.property
  have transfer (S : Finset ↥H) :
      outsideNeighbors G H (S.image Subtype.val) = (outsideNeighbors J Finset.univ S).image Subtype.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨diff,y,hy,e⟩ := Finset.mem_filter.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨inside,off⟩ := Finset.mem_sdiff.mp diff
      let v : ↥H := ⟨x,inside⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => off (Finset.mem_image.mpr ⟨v,h,rfl⟩)⟩,
        z,hz,e⟩,rfl⟩
    · intro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨diff,z,hz,e⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨v.property,?_⟩,
        z.val,Finset.mem_image.mpr ⟨z,hz,rfl⟩,e⟩
      intro hit
      obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp hit
      exact (Finset.mem_sdiff.mp diff).2 (Subtype.ext eq ▸ hw)
  have size (S : Finset ↥H) : (S.image Subtype.val).card = S.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have cardEq (S : Finset ↥H) : (outsideNeighbors G H (S.image Subtype.val)).card = (outsideNeighbors J Finset.univ S).card := by
    rw [transfer]; exact Finset.card_image_of_injective _ Subtype.val_injective
  constructor
  · intro S hn half
    simpa only [size,cardEq] using large _ (imageSub S) (hn.image _) (by rwa [size])
  · intro S hn bound
    simpa only [size,cardEq] using small _ (imageSub S) (hn.image _) (by rwa [size])

/-- The vertices to protect while both endpoint reservoirs are live.
After a splice the two full sets can be replaced by the paths used. -/
def ReservoirPair.vertices {V : Type*} [DecidableEq V] {G : SimpleGraph V} {H : Finset V}
    {k R l t M : ℕ} (B : ReservoirPair G H k R l t M) : Finset V :=
  B.first ∪ B.second ∪ (B.route₁.support.toFinset ∪ B.route₂.support.toFinset)

/-- All reservoir vertices and both entire alternatives lie within the
construction radius of the right root. -/
theorem ReservoirPair.vertices_near_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {k R l t M : ℕ}
    (B : ReservoirPair G H k R l t M) :
    B.vertices ⊆ regionBall G Finset.univ {B.right.val} (M+max l t+2*R) := by
  let ball := regionBall G Finset.univ {B.right.val}
  have start : B.right.val ∈ ball 0 := by simp [ball,regionBall]
  have follow {a b : V} (q : G.Walk a b) (r : ℕ) (ha : a ∈ ball r) :
      q.support.toFinset ⊆ ball (r+q.length) := support_in_ball G _ _ q r ha (by simp)
  have path (q : G.Walk B.left.val B.right.val) (len : q.length ≤ M+max l t) :
      q.support.toFinset ⊆ ball (M+max l t) := by
    intro x hx
    have hz := follow q.reverse 0 start (List.mem_toFinset.mpr
      (by simpa using List.mem_toFinset.mp hx : x ∈ q.reverse.support))
    exact regionBall_mono G _ _ (by simpa using len : 0+q.reverse.length ≤ M+max l t) hz
  have p₁ := path B.route₁ (by rw [B.length₁]; exact Nat.add_le_add B.extra_le (le_max_left ..))
  have p₂ := path B.route₂ (by rw [B.length₂]; exact Nat.add_le_add B.extra_le (le_max_right ..))
  intro x hx
  rcases Finset.mem_union.mp hx with side|route
  · rcases Finset.mem_union.mp side with left|right
    · obtain ⟨q,_,len⟩ := B.left_paths ⟨x,left⟩
      let walk := q.map (Embedding.induce (B.first : Set V)).toHom
      have reach := follow walk (M+max l t) (p₁ (List.mem_toFinset.mpr B.route₁.start_mem_support))
        (List.mem_toFinset.mpr walk.end_mem_support)
      exact regionBall_mono G _ _ (Nat.add_le_add_left (by simpa [walk] using len) _) reach
    · obtain ⟨q,_,len⟩ := B.right_paths ⟨x,right⟩
      let walk := q.map (Embedding.induce (B.second : Set V)).toHom
      have reach := follow walk 0 start (List.mem_toFinset.mpr walk.end_mem_support)
      exact regionBall_mono G _ _ (by rw [zero_add,show walk.length = q.length from Walk.length_map ..]; omega) reach
  · exact regionBall_mono G _ _ (Nat.le_add_right ..) ((Finset.mem_union.mp route).elim (fun h => p₁ h) (fun h => p₂ h))

/-- If the original cycle avoids the enlarged protected neighborhood,
the full component avoids the prescribed neighborhood of W. -/
theorem ReservoirPair.avoids_protected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {k R l t M : ℕ}
    (B : ReservoirPair G H k R l t M) (W circle : Finset V) (gap : ℕ)
    (anchor : B.right.val ∈ circle)
    (far : Disjoint circle (regionBall G Finset.univ W (gap+(M+max l t+2*R)))) :
    Disjoint B.vertices (regionBall G Finset.univ W gap) := by
  apply Finset.disjoint_left.mpr
  intro x hx used
  let v : ↥(Finset.univ : Finset V) := ⟨x,Finset.mem_univ _⟩
  obtain ⟨r,eq,p,len⟩ := walk_to_regionBall G Finset.univ {B.right.val} _ v (B.vertices_near_right hx)
  have hit := regionBall_follow_walk G Finset.univ W p.reverse gap used
  rw [Walk.length_reverse] at hit
  have root := regionBall_mono G _ _ (Nat.add_le_add_left len gap) hit
  exact Finset.disjoint_left.mp far anchor (Finset.mem_singleton.mp eq ▸ root)

/-- Build both live reservoirs and their two routes outside the required neighborhood of W. -/
theorem remote_pair_of_marked_layer (b : ℕ) : ∃ g : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (E D W : Finset V) (gap : ℕ) (_ : E ⊆ D) {o : ↥E} (c : (G.induce (E : Set V)).Walk o o)
      (ℓ h m R k : ℕ),
      let j := Nat.clog 2 ((ℓ+2)^3)
      let p := (500*b+1)^2+1000*b*j*(j+2)+1
      Disjoint E (regionBall G Finset.univ W (gap+((p+1000*b*m*(m+2))+c.length+2*R))) →
      c.IsCycle → c.length = (G.induce (E : Set V)).girth → 8 ≤ c.length →
      (∀ {u : V} (t : G.Walk u u) [NeZero t.length], t.IsCycle → 6 ≤ t.length →
        ∃ B : Finset (ZMod t.length), (∀ x ∈ B, 3 ≤ G.degree (t.getVert x.val)) ∧
          49*t.length ≤ 100*B.card ∧ ∀ x : ZMod t.length, x ∈ B ∨ x+1 ∈ B ∨ x+2 ∈ B) →
      g ≤ ℓ → c.length+1+p ≤ 3*ℓ → 0 < k → k ≤ 2^h →
      p+1000*b*h*(h+2) ≤ R → (c.length+1)*(b+1)^(4*R) < 2^m →
      2*p+c.length/2 < (G.induce (D : Set V)).girth →
      (∀ x ∈ E, regionBall G Finset.univ {x} (2*p) ⊆ D) →
      (∀ x, 2 ≤ G.degree x ∧ G.degree x ≤ b) →
      (∀ S : Finset V, S.Nonempty → S.card < 2^(max j (max m h)) →
        (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
      ∃ l d, (d = 1 ∨ d = 2 ∨ d = 4) ∧ 2*l+d = c.length ∧
        ∃ B : ReservoirPair G Finset.univ k R l (l+d) (p+1000*b*m*(m+2)),
          B.right.val ∈ c.support.toFinset.image Subtype.val ∧ Disjoint B.vertices (regionBall G Finset.univ W gap) := by
  obtain ⟨g,build⟩ := anchored_pair_of_marked_layer b
  refine ⟨g,?_⟩
  intro V _ _ G _ E D W gap sub o c ℓ h m R k j p far cycle shortest long marks big init pos target time pass short collar degrees expand
  obtain ⟨l,d,step,length,B,anchor⟩ := build G E D sub c ℓ h m R k cycle shortest long marks big init pos target time pass short collar degrees expand
  refine ⟨l,d,step,length,B,anchor,B.avoids_protected W _ gap anchor ?_⟩
  apply far.mono
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  · have lim : max l (l+d) ≤ c.length := by omega
    apply regionBall_mono
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left lim _) _) gap

end Erdos64.FixedOrdinaryGirth
