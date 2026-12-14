import Erdos64.ExpanderDegreeShortCycles
import Erdos64.ExpanderDegreeContraction

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles Finset Filter Topology
open scoped Classical
open private induceNeighborFintype localWalkMean_vertex_map from Erdos64.ExpanderEscapeArcs
open private degree_eq_of_rootedBallIso from Erdos64.ExpanderRandomRootedLimit

noncomputable def localHalfLazy {V : Type*} (G : SimpleGraph V)
    [∀ u, Fintype (G.neighborSet u)] : Matrix V V ℝ := fun u v ↦
  (if u = v then 1/2 else 0) + (if G.Adj u v then 1/(2*(G.degree u : ℝ)) else 0)

private theorem half_rows {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [∀ u, Fintype (G.neighborSet u)] [∀ u, Fintype (H.neighborSet u)]
    (e : V ↪ W) {K : Matrix V V ℝ} {J : Matrix W W ℝ} {t : ℕ} {u : V}
    (rows : WalkRowsAgree e (lazySuccessors G) K (lazySuccessors H) J t u) :
    WalkRowsAgree e (lazySuccessors G) (localHalfLazy G) (lazySuccessors H) (localHalfLazy H) t u := by
  induction t generalizing u with
  | zero => trivial
  | succ t ih =>
    obtain ⟨steps,more⟩ := rows
    have deg : G.degree u = H.degree (e u) := by
      have h := congrArg Finset.card steps
      simpa only [card_map,lazySuccessors,card_insert_of_notMem (G.notMem_neighborFinset_self _),card_insert_of_notMem (H.notMem_neighborFinset_self _),card_neighborFinset_eq_degree,Nat.add_left_inj] using h
    refine ⟨steps,fun v hv ↦ ⟨?_, ih (more v hv).2⟩⟩
    have mem : e v ∈ lazySuccessors H (e u) := steps ▸ Finset.mem_map_of_mem e hv
    by_cases h : u = v
    · subst v; simp [localHalfLazy]
    · have a : G.Adj u v := by simpa [lazySuccessors,Ne.symm h] using hv
      have he : e u ≠ e v := e.injective.ne h
      have b : H.Adj (e u) (e v) := by simpa [lazySuccessors,Ne.symm he] using mem
      simp [localHalfLazy,h,he,a,b,deg]

theorem half_power_of_ball_iso {V W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] (H : SimpleGraph W) [DecidableRel H.Adj]
    {o : V} {p : W} {R : ℕ}
    (e : G.induce (rootedBall G o R) ≃g H.induce (rootedBall H p R))
    (root : (e ⟨o,by simp [rootedBall]⟩ : W) = p) (pos : ∀ w, 0 < H.degree w)
    (t : ℕ) (u v : rootedBall G o R) (room : G.edist o u + (t : ENat) ≤ (R : ENat)) :
    localWalkMean (lazySuccessors G) (localHalfLazy G) t u
      (fun xs ↦ eventIndicator (xs[t]? = some (v : V))) = (halfLazy H ^ t) (e u) (e v) := by
  letI := induceNeighborFintype G (rootedBall G o R)
  obtain ⟨src,dst⟩ := walkRowsAgree_of_rootedBallIso G H e root 1 t u room
  calc
    _ = localWalkMean (lazySuccessors H) (localHalfLazy H) t (e u)
          (fun xs ↦ eventIndicator (xs[t]? = some (e v : W))) :=
      (localWalkMean_vertex_map _ _ _ _ _ (half_rows _ src) v).symm.trans
        (localWalkMean_vertex_map _ _ _ _ _ (half_rows _ dst) v)
    _ = _ := by
      have outside (x y : W) (h : y ∉ lazySuccessors H x) : localHalfLazy H x y = 0 := by
        have h' : y ≠ x ∧ ¬ H.Adj x y := by simpa [lazySuccessors] using h
        simp [localHalfLazy,h'.1.symm,h'.2]
      rw [localWalkMean_eq_walkMean _ _ outside]
      have eq : localHalfLazy H = halfLazy H := by
        ext a b; simp only [localHalfLazy,halfLazy]; congr
      rw [eq]
      exact walkMean_vertex _ (fun w ↦ halfLazy_row H w (pos w)) le_rfl _ _

/-- The finite pointwise contraction passes to each vertex pair of the rooted
limit. Both endpoint degrees are read strictly inside the same matching ball. -/
theorem local_half_heat_sq {V : Type*} {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V}
    (H : ∀ i, SimpleGraph (Fin (n i))) (root : ∀ i, Fin (n i))
    (loc : RootedLocallyConverges G o H root) (conn : G.Connected)
    (growth : Tendsto n atTop atTop) (mind : ∀ i v, 3 ≤ (H i).degree v)
    {h : ℝ} (hp : 0 < h)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard)
    (t : ℕ) (u v : V) :
    (G.degree u : ℝ) * (localWalkMean (lazySuccessors G) (localHalfLazy G) t u
      (fun xs ↦ eventIndicator (xs[t]? = some v)))^2 ≤ degreeRate h ^ t * (G.degree v : ℝ) := by
  obtain ⟨p⟩ := conn o u
  obtain ⟨q⟩ := conn o v
  let r := max (p.length+t) q.length
  have d : p.length+t ≤ r := le_max_left _ _
  have dv : q.length ≤ r := le_max_right _ _
  have du : p.length ≤ r := (Nat.le_add_right _ _).trans d
  have room : G.edist o u + (t : ENat) ≤ ((r+1 : ℕ) : ENat) := by
    refine (add_le_add_right p.edist_le _).trans ?_
    exact_mod_cast d.trans (Nat.le_succ r)
  have hu : G.edist o u ≤ (r : ENat) := p.edist_le.trans (by exact_mod_cast du)
  have hv : G.edist o v ≤ (r : ENat) := q.edist_le.trans (by exact_mod_cast dv)
  let a : rootedBall G o (r+1) := ⟨u,hu.trans (by exact_mod_cast Nat.le_succ r)⟩
  let b : rootedBall G o (r+1) := ⟨v,hv.trans (by exact_mod_cast Nat.le_succ r)⟩
  let P := localWalkMean (lazySuccessors G) (localHalfLazy G) t u
    (fun xs ↦ eventIndicator (xs[t]? = some v))
  have ng : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp growth
  have vg : Tendsto (fun i ↦ volume (H i)) atTop atTop := tendsto_atTop_mono (fun i ↦ by
    have low := volume_lower (H i) (mind i)
    rw [Fintype.card_fin] at low
    linarith [show (0:ℝ) ≤ n i by positivity]) ng
  have vanish : Tendsto (fun i ↦ (G.degree v : ℝ) / volume (H i)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp vg).const_mul (G.degree v : ℝ)
  have conv := ((tendsto_const_nhds (x := P)).sub vanish).pow 2
  apply le_of_tendsto (by simpa using conv.const_mul (G.degree u : ℝ))
  obtain ⟨N,agree⟩ := loc (r+1)
  filter_upwards [eventually_ge_atTop N] with i hi
  obtain ⟨e,he⟩ := agree i hi
  have pos (w) : 0 < (H i).degree w := by have := mind i w; omega
  have eq : P = (halfLazy (H i) ^ t) (e a) (e b) := half_power_of_ball_iso G (H i) e he pos t a b room
  have eu : G.degree u = (H i).degree (e a) := degree_eq_of_rootedBallIso e he a hu
  have ev : G.degree v = (H i).degree (e b) := degree_eq_of_rootedBallIso e he b hv
  change (G.degree u : ℝ)*(P - (G.degree v : ℝ)/volume (H i))^2 ≤ _
  rw [eu,ev,eq]
  exact degree_pointwise_sq (H i) hp pos (expand i) _ _ t

theorem local_half_heat_bound {V : Type*} {n : ℕ → ℕ} [∀ i, Nonempty (Fin (n i))]
    (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)] {o : V}
    (H : ∀ i, SimpleGraph (Fin (n i))) (root : ∀ i, Fin (n i))
    (loc : RootedLocallyConverges G o H root) (conn : G.Connected)
    (growth : Tendsto n atTop atTop) (mind : ∀ i v, 3 ≤ (H i).degree v)
    {h : ℝ} (hp : 0 < h)
    (expand : ∀ i (S : Finset (Fin (n i))), 2*setVolume (H i) S ≤ setVolume (H i) univ →
      h*(setVolume (H i) S : ℝ) ≤ (cutEdges (H i) (S : Set (Fin (n i)))).ncard)
    (t : ℕ) (u v : V) (pu : 0 < G.degree u) :
    localWalkMean (lazySuccessors G) (localHalfLazy G) t u (fun xs ↦ eventIndicator (xs[t]? = some v)) ≤
      (Real.sqrt (degreeRate h))^t * Real.sqrt ((G.degree v : ℝ)/(G.degree u : ℝ)) := by
  have sq := local_half_heat_sq G H root loc conn growth mind hp expand t u v
  have pos : (0:ℝ) < G.degree u := by exact_mod_cast pu
  rw [mul_comm (G.degree u : ℝ)] at sq
  have bd := (le_div_iff₀ pos).mpr sq
  rw [mul_div_assoc] at bd
  have rate := (degreeRate_bounds hp).1.le
  have power (j : ℕ) : Real.sqrt (degreeRate h ^ j) = Real.sqrt (degreeRate h) ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg rate _),ih]
  have up := Real.sqrt_le_sqrt bd
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (pow_nonneg rate _),power] at up
  exact (le_abs_self _).trans up

end Erdos64.ExpanderDegreeMoments

