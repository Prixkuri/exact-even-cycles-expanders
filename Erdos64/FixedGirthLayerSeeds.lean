import Erdos64.FixedGirthLayers

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Move a starting ball from the preceding layer to the ambient graph
with the cycle interior deleted. The third edge costs exactly one extra
step and every vertex of the old ball still contributes. -/
theorem project_exit_ball (G : SimpleGraph V) [DecidableRel G.Adj]
    (D allowed : Finset V) {u v : ↥D} (edge : G.Adj u.val v.val)
    (outside : Finset ↥D) (root : u.val ∈ allowed)
    (safe : ∀ x ∈ outside, x.val ∈ allowed) (r : ℕ) :
    (regionBall (G.induce (D : Set V)) outside {v} r).card ≤
      (regionBall G allowed {u.val} (r+1)).card := by
  let J := G.induce (D : Set V)
  let B := regionBall J outside {v} r
  have incl : B.image Subtype.val ⊆ regionBall G allowed {u.val} (r+1) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    let t : ↥outside := ⟨y,regionBall_subset J outside _ r hy⟩
    obtain ⟨a,ha,p,len⟩ := walk_to_regionBall J outside {v} r t hy
    let e : J.induce (outside : Set ↥D) ↪g G :=
      (Embedding.induce (G := J) (outside : Set ↥D)).trans (Embedding.induce (D : Set V))
    have eq := Finset.mem_singleton.mp ha
    have startEdge : G.Adj u.val (e a) := by change G.Adj u.val a.val.val; rw [eq]; exact edge
    let q := (p.map e.toHom).cons startEdge
    have onq (z) (hz : z ∈ q.support) : z ∈ allowed := by
      rcases List.mem_cons.mp hz with rfl|hit
      · exact root
      · rw [Walk.support_map] at hit
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hit
        exact safe _ w.property
    have reach := support_in_ball G allowed {u.val} q 0
      (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,root⟩) onq
    exact regionBall_mono G _ _ (by simpa [q] using Nat.add_le_add_right len 1)
      (reach (List.mem_toFinset.mpr q.end_mem_support))
  exact (Finset.card_image_of_injective B Subtype.val_injective) ▸ Finset.card_le_card incl

/-- The actual seed bound needed by the double-reservoir construction.
Only the selected exit edge and ambient minimum degree two are required. -/
theorem seed_from_layer_exit (G : SimpleGraph V) [DecidableRel G.Adj]
    (D allowed : Finset V) {u v : ↥D} (c : (G.induce (D : Set V)).Walk u u) (hc : c.IsCycle)
    (edge : G.Adj u.val v.val) (outside : v ∉ c.support)
    (root : u.val ∈ allowed) (keep : ∀ x : ↥D, x ∉ c.support → x.val ∈ allowed)
    (ℓ b : ℕ) :
    let h := Nat.clog 2 ((ℓ+2)^3)
    let r := (500*b+1)^2+1000*b*h*(h+2)
    2*r+2+c.length/2 < (G.induce (D : Set V)).girth →
    regionBall G Finset.univ {v.val} (r+1) ⊆ D →
    (∀ x, 2 ≤ G.degree x) →
    (∀ S : Finset V, S.Nonempty → S.card < 2^h →
      (2/1000 : ℝ)/Real.sqrt (scale S.card)*S.card ≤ ((outsideNeighbors G Finset.univ S).card : ℝ)*b) →
    (ℓ+2)^3 ≤ (regionBall G allowed {u.val} (r+1)).card := by
  intro h r short collar minimum expand
  exact (cubic_exit_ball_in_induced G D c hc edge outside ℓ b short collar minimum expand).trans
    (project_exit_ball G D allowed edge _ root (fun x hx => keep x (fun m =>
      (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr m))) r)

omit [Fintype V] [DecidableEq V] in
private theorem lift_layer_walk {G : SimpleGraph V} (D : Finset V) {u v : V}
    (p : G.Walk u v) (safe : ∀ x ∈ p.support, x ∈ D) :
    ∃ q : (G.induce (D : Set V)).Walk ⟨u,safe _ p.start_mem_support⟩ ⟨v,safe _ p.end_mem_support⟩,
      q.map (Embedding.induce (D : Set V)).toHom = p := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | cons e q ih =>
    obtain ⟨q',eq⟩ := ih (fun x hx => safe x (List.mem_cons_of_mem _ hx))
    exact ⟨.cons (by exact e) q',by rw [Walk.map_cons,eq]⟩

/-- A short arc with a deleted internal vertex forces separation in the
remaining ambient graph. The collar need only contain the ball of the
claimed radius, and girth is used only in the preceding layer. -/
theorem separated_roots_of_deleted_arc (G : SimpleGraph V) [DecidableRel G.Adj]
    (D allowed : Finset V) {u v : ↥allowed} (ud : u.val ∈ D) (vd : v.val ∈ D)
    (arc : (G.induce (D : Set V)).Walk ⟨u.val,ud⟩ ⟨v.val,vd⟩) (simple : arc.IsPath)
    (cut : ∃ x ∈ arc.support, x.val ∉ allowed) (p : ℕ)
    (short : 2*p+arc.length < (G.induce (D : Set V)).girth)
    (collar : regionBall G Finset.univ {u.val} (2*p) ⊆ D) :
    ∀ path : (G.induce (allowed : Set V)).Walk u v, 2*p < path.length := by
  intro path
  by_contra! small
  let e := Embedding.induce (G := G) (allowed : Set V)
  let q := path.bypass.map e.toHom
  have len : q.length ≤ 2*p := by simpa [q] using path.length_bypass_le.trans small
  have hq : q.IsPath := (Walk.map_isPath_iff_of_injective e.injective).mpr path.bypass_isPath
  have safe : ∀ x ∈ q.support, x ∈ allowed := by
    intro x hx
    rw [show q.support = path.bypass.support.map Subtype.val from Walk.support_map ..] at hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    exact t.property
  have ball := support_in_ball G Finset.univ {u.val} q 0 (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩) (by simp)
  have onD : ∀ x ∈ q.support, x ∈ D := fun x hx => collar (regionBall_mono G _ _
    (by simpa using len : 0+q.length ≤ 2*p) (ball (List.mem_toFinset.mpr hx)))
  obtain ⟨walk,eq⟩ := lift_layer_walk D q onD
  have len' : walk.length = q.length := by simpa only [Walk.length_map] using congrArg Walk.length eq
  have hw : walk.IsPath := (Walk.map_isPath_iff_of_injective (Embedding.induce (G := G) (D : Set V)).injective).mp (eq ▸ hq)
  have same := eq_of_isPath_of_length_add_lt_girth hw simple (by omega)
  obtain ⟨x,hx,deleted⟩ := cut
  apply deleted (safe _ ?_)
  rw [← eq,Walk.support_map,same]
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

end Erdos64.FixedOrdinaryGirth
