import Erdos64.ExpanderDegreeCycleExits

namespace Erdos64.ExpanderDegreeMoments
open SimpleGraph MeasureTheory ExpanderExactCycles Finset
open scoped Classical ENNReal

variable {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

def HasHalfEscapeArcs : Prop :=
  ∃ S : Finset ℕ, S.Nonempty ∧ (S.gcd id = 1 ∨ S.gcd id = 2) ∧
    ∀ s ∈ S, 0 < s ∧ HalfEscapeArc G s

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fact (∀ v, 0 < G.degree v)]

theorem halfEscapeArcs_of_noFiniteShore_two (conn : G.Connected)
    (cuts : NoFiniteShore G 2) (degrees : ∀ v, 3 ≤ G.degree v)
    (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) :
    HasHalfEscapeArcs G := by
  classical
  obtain ⟨u,c,hc,_,ι,inst,start,starts,mass⟩ :=
    exists_induced_cycle_positive_samples G conn cuts degrees cyc escape transient meeting
  letI := inst
  let root : Fin c.length ↪ V := ⟨fun i ↦ c.getVert i.val,fun i j h ↦ Fin.ext
    (hc.getVert_injOn' (by change i.val ≤ c.length-1; have := i.isLt; omega)
      (by change j.val ≤ c.length-1; have := j.isLt; omega) h)⟩
  have eqK : univ.map root = c.support.toFinset := by
    ext z
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact List.mem_toFinset.mpr (c.getVert_mem_support _)
    · intro h
      obtain ⟨t,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp h)
      rcases le.lt_or_eq with h | rfl
      · exact mem_map.mpr ⟨⟨t,h⟩,mem_univ _,rfl⟩
      · have size := hc.three_le_length
        exact mem_map.mpr ⟨⟨0,by omega⟩,mem_univ _,by simp [root]⟩
  obtain ⟨k,L,lt,positive⟩ := cycleSampleWindow_positive G root start
    (by simpa only [eqK] using starts) transient meeting (by simpa only [eqK] using mass)
  obtain ⟨H,N,single,⟨B,hB,size⟩,exits⟩ := positive_cycle_matched_exits G root start lt positive
  obtain ⟨T,sub,three⟩ := le_card_iff_exists_subset_card.mp size
  let f := T.orderEmbOfFin three
  have sorted : ({f 0,f 1,f 2} : Finset _) ⊆ B := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> exact sub (T.orderEmbOfFin_mem three _)
  have hT : MatchablePorts H N {f 0,f 1,f 2} := by
    intro X hX
    apply hB X
    intro z hz
    have mem := hX hz
    cases z with
    | inl x => simpa using mem
    | inr x => exact inr_mem_disjSum.mpr (sorted (inr_mem_disjSum.mp mem))
  obtain ⟨nonempty,gcd⟩ := positivePortIncrements_gcd _ single (matchablePorts_augment H N)
    (f.strictMono (by decide : (0 : Fin 3) < 1)) (f.strictMono (by decide : (1 : Fin 3) < 2)) hT
  refine ⟨_,nonempty,gcd,fun s hs ↦ ?_⟩
  obtain ⟨nz,mem⟩ := mem_erase.mp hs
  obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp mem
  obtain ⟨ordered,matched⟩ := (mem_filter.mp ij).2
  obtain ⟨d,⟨distinct,contain,l,r,hl,hr,sep,out,stay⟩,pos⟩ := exits i j ordered.ne matched
  obtain ⟨p,q,hp,hq,sp,sq,len⟩ := cycle_paths_of_port_indices c hc ordered
  refine ⟨Nat.pos_of_ne_zero nz,halfEscapeArc_join G l r p q hl hr hp hq sep out stay contain ?_ len
    (shoreExit_uniform_tail G start d distinct pos)⟩
  intro z hz
  have inK : z ∈ univ.map root := eqK.symm ▸ List.mem_toFinset.mpr (hz.elim (fun h ↦ sp h) (fun h ↦ sq h))
  by_cases hi : z = root i
  · simp [hi]
  by_cases hj : z = root j
  · simp [hj]
  simp [hi,hj,inK]

theorem hasHalfEscapeArcs (conn : G.Connected) (noOne : NoFiniteShore G 1)
    (degrees : ∀ v, 3 ≤ G.degree v) (cyc : ∃ u, ∃ c : G.Walk u u, c.IsCycle)
    (transient : ∀ u, ∀ᵐ z ∂halfPathMeasure G u, TransientTrace G u z)
    (meeting : ∀ u v, ∀ᵐ z ∂(halfPathMeasure G u).prod (halfPathMeasure G v), FiniteMeet z.1 z.2)
    (escape : ∀ (S : Finset V) u,
      Set.Infinite {w | ∃ p : G.Walk u w, ∀ z ∈ p.support.tail, z ∉ S} →
      0 < halfPathMeasure G u {z | ∀ i, z (i+1) ∉ S}) : HasHalfEscapeArcs G := by
  by_cases cuts : NoFiniteShore G 2
  · exact halfEscapeArcs_of_noFiniteShore_two G conn cuts degrees cyc transient meeting escape
  obtain ⟨s,small,arc⟩ := halfEscapeArc_of_finite_two_cut G noOne cuts degrees transient meeting escape
  refine ⟨{s},singleton_nonempty _,by simpa using small,fun t ht ↦ ?_⟩
  obtain rfl := mem_singleton.mp ht
  exact ⟨by omega,arc⟩

end Erdos64.ExpanderDegreeMoments
