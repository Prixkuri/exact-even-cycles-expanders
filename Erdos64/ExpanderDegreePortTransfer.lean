import Erdos64.ExpanderDegreeEscapeArcs

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph ExpanderExactCycles Finset
open scoped Classical
open private half_rows from Erdos64.ExpanderDegreeHeatLimit
open private induceNeighborFintype walk_in_rootedBall rootedBallIso_edist_le from Erdos64.ExpanderEscapeArcs

private theorem arcWindow_map {U W : Type*} (e : U ↪ W) (A : Finset U) (k : ℕ)
    (xs ys : List U) :
    ArcWindowSafe (A.map e) k (xs.map e) (ys.map e) ↔ ArcWindowSafe A k xs ys := by
  have atImage (xs : List U) (t : ℕ) (z : U) :
      (xs.map e)[t]? = some (e z) ↔ xs[t]? = some z := by
    simp only [List.getElem?_map]
    cases xs[t]? <;> simp [e.injective.eq_iff]
  have preimage (xs : List U) (t : ℕ) (z : W) (h : (xs.map e)[t]? = some z) :
      ∃ w, xs[t]? = some w ∧ e w = z := by
    simpa [List.getElem?_map,Option.map_eq_some_iff] using h
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro t z pos bound hit mem
      exact h.1 t (e z) pos bound ((atImage xs t z).2 hit) (mem_map_of_mem e mem)
    · intro t z pos bound hit mem
      exact h.2.1 t (e z) pos bound ((atImage ys t z).2 hit) (mem_map_of_mem e mem)
    · intro b c z hb hc hit meet
      exact h.2.2 b c (e z) hb hc ((atImage xs b z).2 hit) ((atImage ys c z).2 meet)
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro t z pos bound hit mem
      obtain ⟨w,hw,rfl⟩ := preimage xs t z hit
      exact h.1 t w pos bound hw (by simpa using mem)
    · intro t z pos bound hit mem
      obtain ⟨w,hw,rfl⟩ := preimage ys t z hit
      exact h.2.1 t w pos bound hw (by simpa using mem)
    · intro b c z hb hc hit meet
      obtain ⟨w,hw,rfl⟩ := preimage xs b z hit
      exact h.2.2 b c w hb hc hw ((atImage ys c w).1 meet)

private theorem halfEscapeMass_map {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
    [∀ u, Fintype (F.neighborSet u)] [∀ v, Fintype (G.neighborSet v)]
    (e : U ↪ V) (A : Finset U) {k : ℕ} {u v : U}
    (left : WalkRowsAgree e (lazySuccessors F) (localHalfLazy F)
      (lazySuccessors G) (localHalfLazy G) k u)
    (right : WalkRowsAgree e (lazySuccessors F) (localHalfLazy F)
      (lazySuccessors G) (localHalfLazy G) k v) :
    halfEscapeMass G (A.map e) (e u) (e v) k = halfEscapeMass F A u v k := by
  unfold halfEscapeMass
  rw [← localWalkMean_map e _ _ _ _ left]
  simp_rw [← localWalkMean_map e _ _ _ _ right,arcWindow_map]

/-- A rooted ball containing all departures in the two walk windows
determines their exact joint escape probability for the half-lazy kernel. -/
theorem halfEscapeMass_ballIso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    [∀ u, Fintype (G.neighborSet u)] [∀ v, Fintype (H.neighborSet v)]
    {o : V} {p : W} {R : ℕ}
    (e : G.induce (rootedBall G o R) ≃g H.induce (rootedBall H p R))
    (root : (e ⟨o,by simp [rootedBall]⟩ : W) = p) (A : Finset (rootedBall G o R))
    {u v : rootedBall G o R} {k : ℕ}
    (hu : G.edist o u + (k : ENat) ≤ (R : ENat)) (hv : G.edist o v + (k : ENat) ≤ (R : ENat)) :
    let src := Function.Embedding.subtype (rootedBall G o R)
    let dst := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype (rootedBall H p R))
    halfEscapeMass G (A.map src) u v k = halfEscapeMass H (A.map dst) (e u : W) (e v : W) k := by
  letI := induceNeighborFintype G (rootedBall G o R)
  obtain ⟨su,du⟩ := walkRowsAgree_of_rootedBallIso G H e root 1 k u hu
  obtain ⟨sv,dv⟩ := walkRowsAgree_of_rootedBallIso G H e root 1 k v hv
  exact (halfEscapeMass_map _ A (half_rows _ su) (half_rows _ sv)).trans
    (halfEscapeMass_map _ A (half_rows _ du) (half_rows _ dv)).symm

def HalfWindowIncrement {V : Type} (G : SimpleGraph V) [∀ u, Fintype (G.neighborSet u)]
    (o : V) (B s k : ℕ) : Prop :=
  ∃ (A : Finset V) (u v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧
    (∀ z ∈ p.support, z ∈ A) ∧ (∀ z ∈ q.support, z ∈ A) ∧ q.length = p.length+s ∧
    p.length+q.length ≤ B ∧ A.card ≤ B ∧ (∀ z ∈ A, G.edist o z ≤ (B : ENat)) ∧
    1 / ((B : ℝ) + 1) ≤ halfEscapeMass G A u v k

theorem HalfWindowIncrement.transfer {V W : Type}
    {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)]
    {H : SimpleGraph W} [∀ v, Fintype (H.neighborSet v)]
    {o : V} {w : W} {B s k : ℕ} (inc : HalfWindowIncrement G o B s k)
    (e : G.induce (rootedBall G o (B+B+k)) ≃g H.induce (rootedBall H w (B+B+k)))
    (he : (e ⟨o,by simp [rootedBall]⟩ : W) = w) : HalfWindowIncrement H w B s k := by
  classical
  obtain ⟨A,u,v,p,q,hp,hq,sp,sq,len,size,card,rad,mass⟩ := inc
  let T := rootedBall G o (B+B+k)
  let src := SimpleGraph.Embedding.induce (G := G) T
  let dst := (SimpleGraph.Embedding.induce (G := H) _).comp e.toEmbedding
  have sub (z) (hz : z ∈ A) : z ∈ T := (rad z hz).trans (by exact_mod_cast (by omega : B ≤ B+B+k))
  let F := A.subtype (· ∈ T)
  have srcEq : F.map (Function.Embedding.subtype T) = A := by
    ext z
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact Finset.mem_subtype.mp ha
    · intro hz
      exact ⟨⟨z,sub z hz⟩,Finset.mem_subtype.mpr hz,rfl⟩
  have cf : F.card = A.card := by rw [← srcEq,card_map]
  have hu := sp u p.start_mem_support
  have hv := sp v p.end_mem_support
  let u' : T := ⟨u,sub _ hu⟩
  let v' : T := ⟨v,sub _ hv⟩
  let E := F.map dst.toEmbedding
  have route (l : G.Walk u v) (hl : l.IsPath) (sl : ∀ z ∈ l.support, z ∈ A) (bl : l.length ≤ B) :
      ∃ t : H.Walk (dst u') (dst v'), t.IsPath ∧ t.length = l.length ∧ ∀ z ∈ t.support, z ∈ E := by
    have room : G.edist o u + (l.length : ENat) ≤ ((B+B+k : ℕ) : ENat) := by
      exact (add_le_add (rad u hu) (by exact_mod_cast bl : (l.length : ENat) ≤ B)).trans
        (by simp only [Nat.cast_add]; exact le_self_add)
    obtain ⟨b,hb⟩ := walk_in_rootedBall l room u'.property v'.property
    have simple : b.IsPath := (Walk.map_isPath_iff_of_injective src.injective).mp
      (show (b.map src.toHom).IsPath by rw [show b.map src.toHom = l from hb]; exact hl)
    refine ⟨b.map dst.toHom,Walk.map_isPath_of_injective dst.injective simple,?_,?_⟩
    · simpa using congrArg Walk.length hb
    · intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      apply Finset.mem_map.mpr
      refine ⟨a,Finset.mem_subtype.mpr (sl a.val ?_),rfl⟩
      rw [← hb,Walk.support_map]
      exact List.mem_map.mpr ⟨a,ha,rfl⟩
  obtain ⟨p',hp',lp,sp'⟩ := route p hp sp (by omega)
  obtain ⟨q',hq',lq,sq'⟩ := route q hq sq (by omega)
  refine ⟨E,_,_,p',q',hp',hq',sp',sq',by omega,by omega,by simpa [E,cf] using card,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    exact (rootedBallIso_edist_le e he a).trans (rad _ (Finset.mem_subtype.mp ha))
  ·
    have room (z : T) (hz : z.val ∈ A) : G.edist o z.val + (k : ENat) ≤ ((B+B+k : ℕ) : ENat) := by
      simp only [Nat.cast_add]
      exact add_le_add_right ((rad _ hz).trans le_self_add) _
    have eq := halfEscapeMass_ballIso G H e he F (room u' hu) (room v' hv)
    change halfEscapeMass G (F.map (Function.Embedding.subtype T)) u v k =
      halfEscapeMass H E (dst u') (dst v') k at eq
    rw [srcEq] at eq
    exact mass.trans_eq eq

theorem HalfWindowIncrement.mono {V : Type} {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)]
    {o : V} {B F s k : ℕ} (h : HalfWindowIncrement G o B s k) (le : B ≤ F) :
    HalfWindowIncrement G o F s k := by
  obtain ⟨A,u,v,p,q,hp,hq,sp,sq,len,size,card,rad,mass⟩ := h
  refine ⟨A,u,v,p,q,hp,hq,sp,sq,len,size.trans le,card.trans le,fun z hz ↦
    (rad z hz).trans (by exact_mod_cast le),?_⟩
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right le 1)).trans mass

theorem HasHalfEscapeArcs.exists_uniform_bounds {V : Type} {G : SimpleGraph V} [∀ u, Fintype (G.neighborSet u)]
    (arcs : HasHalfEscapeArcs G) (conn : G.Connected) (o : V) :
    ∃ (S : Finset ℕ) (B : ℕ), S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧
      ∀ s ∈ S, 0 < s ∧ (∀ k, HalfWindowIncrement G o B s k) := by
  classical
  obtain ⟨S,ne,gcd,all⟩ := arcs
  have each (s) (hs : s ∈ S) : ∃ B, (∀ k, HalfWindowIncrement G o B s k) := by
    obtain ⟨_,A,u,v,p,q,hp,hq,stay,len,δ,pos,mass⟩ := all s hs
    obtain ⟨N,hn⟩ := exists_nat_one_div_lt pos
    let r (z : V) := ((conn.preconnected o z).some).length
    let B := max (max (p.length + q.length) A.card) (max (A.sup r) N)
    have nr : N ≤ B := (le_max_right ..).trans (le_max_right ..)
    refine ⟨B,fun k ↦ ⟨A,u,v,p,q,hp,hq,fun z hz ↦ stay z (Or.inl hz),fun z hz ↦ stay z (Or.inr hz),len,(le_max_left ..).trans (le_max_left ..),
      (le_max_right ..).trans (le_max_left ..),?_,?_⟩⟩
    · intro z hz
      have bound : r z ≤ B := (Finset.le_sup hz).trans ((le_max_left ..).trans (le_max_right ..))
      exact ((conn.preconnected o z).some).edist_le.trans (by exact_mod_cast bound)
    ·
      exact (one_div_le_one_div_of_le (by positivity : (0:ℝ) < N + 1)
        (by exact_mod_cast Nat.add_le_add_right nr 1)).trans (hn.le.trans (mass k))
  choose! b hb using each
  exact ⟨S,S.sup b,ne,gcd,fun s hs ↦ ⟨(all s hs).1,fun k ↦ (hb s hs k).mono (Finset.le_sup hs)⟩⟩

end Erdos64.ExpanderDegreeMoments


