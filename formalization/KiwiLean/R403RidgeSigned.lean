import KiwiLean.R403RidgeFrame

/-! # The two signed jumps, fibrewise

Only hyperplanes transverse to the ridge may be discarded, using the
spectral null-set theorem. Both changes are identities of operators:
there is no subtraction of infinite traces.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace KiwiLean.R403

variable {E T H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Set E} {S : Slab E T ι} {l : T →L[ℝ] ℝ} {w v : T} {d : E}

theorem Slab.closed_parallelBand (S : Slab E T ι) (l : T →L[ℝ] ℝ)
    (hc : IsClosed K) (z : E) : IsClosed (S.parallelBand l K z) := by
  let J := S.tangent.comp l.ker.subtypeL
  have he : S.parallelBand l K z =
      (fun x => S.p + x) ⁻¹' K ∩ (fun x => x-z) ⁻¹' (J.toLinearMap.range : Set E) := by
    ext x
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,by change S.tangent u = z+S.tangent u-z; abel⟩
    · rintro ⟨u,hu⟩
      exact ⟨u,by change z+J u = x; rw [show J u = x-z from hu,add_sub_cancel]⟩
  rw [he]
  exact (hc.preimage (continuous_const.add continuous_id)).inter
    (J.toLinearMap.range.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))

variable [MeasurableSpace E] [BorelSpace E] {P : Set E → H →L[ℂ] H}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem Spectral.signed_change (hp : Spectral P) {A B C D N : Set E}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (hd : MeasurableSet D)
    (hn : MeasurableSet N) (hz : P N = 0)
    (h : ∀ z ∉ N, (z ∈ A \ B ↔ z ∈ C) ∧ (z ∈ B \ A ↔ z ∈ D)) :
    P A - P B = P C - P D := by
  have he {X Y : Set E} (hx : MeasurableSet X) (hy : MeasurableSet Y)
      (hu : ∀ z ∉ N, z ∈ X ↔ z ∈ Y) : P X = P Y := by
    have hh : X \ N = Y \ N := by
      ext z
      by_cases hz' : z ∈ N
      · simp [hz']
      · simp [hz',hu z hz']
    rw [← hp.diff_null hx hn hz,← hp.diff_null hy hn hz,hh]
  have h₁ := he (ha.diff hb) hc (fun z hz' => (h z hz').1)
  have h₂ := he (hb.diff ha) hd (fun z hz' => (h z hz').2)
  apply ContinuousLinearMap.ext
  intro x
  rw [sub_apply,sub_apply,
    hp.split ha hb,hp.split hb ha,inter_comm B A,h₁,h₂]
  abel

variable [Finite ι]

theorem RidgeFrame.fibre_jumps (B : RidgeFrame K S l w d) (hc : IsClosed K)
    (hv : 0 < l v) (hm : S.RegularMotion (S.tangent v)) (hP : Spectral P) (s : l.ker)
    (hz : P (fibreCut (S.tangent s) (S.exceptional l)) = 0) :
    let Q := fun D => P (fibreCut (S.tangent s) D)
    Q (S.border (S.tangent v) 0) - Q (S.border (-S.tangent v) 0) =
      Q (S.parallelBand l K 0) - Q (S.parallelBand l K (S.tangent w)) ∧
    Q (S.border (S.tangent v) S.width) - Q (S.border (-S.tangent v) S.width) =
      Q (S.parallelBand l K (d-S.tangent w)) - Q (S.parallelBand l K d) := by
  have hn : MeasurableSet (fibreCut (S.tangent s) (S.exceptional l)) := by
    rw [S.exceptional_fibre l]
    exact (S.transverseSlab l).measurable_bad s
  have hm' : S.RegularMotion (S.tangent (-v)) := by rw [map_neg]; exact hm.neg S
  have ha (m : E) (b : ℝ) :=
    measurable_fibreCut (S.measurable_border m b) (S.tangent s)
  have hb (a : E) :=
    measurable_fibreCut (S.closed_parallelBand l hc a).measurableSet (S.tangent s)
  dsimp only
  rw [← map_neg S.tangent v]
  constructor
  · apply hP.signed_change (ha _ _) (ha _ _) (hb _) (hb _) hn hz
    intro θ hθ
    let z := S.tangent s + θ
    have ht : z ∉ S.exceptional l := hθ
    have h₁ := S.active_iff l B.closed hm (Or.inl rfl) ht
    have h₂ := S.active_iff l B.closed hm' (Or.inl rfl) ht
    dsimp only [z] at h₁ h₂
    simpa only [Set.mem_sdiff, fibreCut, mem_ofPred_eq, ← h₁, ← h₂, z] using B.lower_differences hv z
  · apply hP.signed_change (ha _ _) (ha _ _) (hb _) (hb _) hn hz
    intro θ hθ
    let z := S.tangent s + θ
    have ht : z ∉ S.exceptional l := hθ
    have h₁ := S.active_iff l B.closed hm (Or.inr rfl) ht
    have h₂ := S.active_iff l B.closed hm' (Or.inr rfl) ht
    dsimp only [z] at h₁ h₂
    simpa only [Set.mem_sdiff, fibreCut, mem_ofPred_eq, ← h₁, ← h₂, z] using B.upper_differences hv z

end KiwiLean.R403
