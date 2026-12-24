import KiwiLean.R403Faces
import KiwiLean.R403Exchange

/-!
# R403 §3: simultaneous fiberwise exchange and existence of an opposite face

Under the open-slab description of the interior and the a.e. stationary
comparison, the two open-face projections can be exchanged for almost every
tangential shift. We also obtain a nonempty opposite face from the atom at
zero. This is a pairing result, *not* the equal-area assertion of §6.
-/

open Filter Set MeasureTheory Topology TopologicalSpace
noncomputable section
namespace KiwiLean.R403

section Spectral

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P : Set E → H →L[ℂ] H}

lemma Spectral.orthogonal (hP : Spectral P) {S T : Set E} (hs : MeasurableSet S)
    (ht : MeasurableSet T) (hd : Disjoint S T) : P S * P T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, hP.inter hs ht, disjoint_iff_inter_eq_empty.mp hd, hP.empty]

lemma Spectral.idempotent (hP : Spectral P) {S : Set E} (hs : MeasurableSet S) :
    P S * P S = P S := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, hP.inter hs hs, inter_self]

end Spectral

namespace Slab

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [Finite ι]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    (W : Slab E L ι) {K : Set E} {γ : ℝ}

/-- Equations (3) and (4) combined, fiberwise. This does not claim a
measurable selection of the partial isometries, nor a direct integral. -/
theorem ae_fiber_exchange
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H}
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure L) [ν.IsAddHaarMeasure]
    (hK : W.Describes K) (hP : Spectral P)
    (hself : ∀ S, MeasurableSet S → IsSelfAdjoint (P S))
    (hM : Continuous M) (hproj : ∀ z, IsStarProjection (M z))
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ) :
    ∀ᵐ s ∂ν, ∃ V : H →L[ℂ] H,
      star V * V = P (W.face s 0) ∧ V * star V = P (W.face s W.width) ∧
      ∀ X : H →L[ℂ] H, Commute X (M (W.base s)) →
        Commute X (P (cutoff K (W.base s)) + P (W.face s 0)) →
        Commute X (P (cutoff K (W.base s)) + P (W.face s W.width)) →
        Commute X (P (W.face s 0)) → Commute X (P (W.face s W.width)) → Commute X V := by
  have hp {S : Set E} (hs : MeasurableSet S) : IsStarProjection (P S) :=
    ⟨hP.idempotent hs, hself S hs⟩
  filter_upwards [W.ae_face_bounds μ ν hK hP hM hγ hcmp] with s h
  have hc := measurable_cutoff K (W.base s)
  have ha := W.measurable_face s 0
  have hd := W.measurable_face s W.width
  exact hilbert_projection_exchange hlt (hp hc) (hp ha) (hp hd) (hproj _)
    (hP.orthogonal hc ha (W.disjoint_face hK s (Or.inl rfl)))
    (hP.orthogonal hc hd (W.disjoint_face hK s (Or.inr rfl))) h.1 h.2

omit [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ L]
    [BorelSpace L] [MeasurableSpace L] in
lemma isOpen_lower : IsOpen {s | W.clear (W.tangent s)} := by
  unfold clear
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((W.wall i).continuous.comp W.tangent.continuous) continuous_const

/-- An open lower face forces an open upper face. This only uses the Banach
projection obstruction and does not assume self-adjointness, the partial
isometry construction, tangential covariance, or the trace identity. -/
theorem opposite_face_of_stationary
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H}
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure L) [ν.IsAddHaarMeasure]
    (hK : W.Describes K) (hP : Spectral P) (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hid : ∀ z x, M z (M z x) = M z x)
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ)
    (hlower : ∃ s, W.clear (W.tangent s)) :
    ∃ x, W.height x = W.width ∧ W.clear x := by
  by_contra hnone
  have hpos := W.isOpen_lower.measure_pos ν hlower
  obtain ⟨s, hs, h₁, h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae (W.ae_face_bounds μ ν hK hP hM hγ hcmp))
  have hempty : W.face s W.width = ∅ := by
    refine eq_empty_of_forall_notMem fun θ hθ ↦ ?_
    exact hnone ⟨W.tangent s + θ, by rw [map_add, W.parallel, zero_add, hθ.1], hθ.2⟩
  rw [hempty, hP.empty, add_zero] at h₂
  have hz : 0 ∈ W.face s 0 := ⟨map_zero _, by rw [add_zero]; exact hs⟩
  obtain ⟨v, hv, hv'⟩ := hatom
  have hc := measurable_cutoff K (W.base s)
  have ha := W.measurable_face s 0
  have hdis := W.disjoint_face hK s (Or.inl (rfl : (0 : ℝ) = 0))
  have hAv : P (W.face s 0) v = v := by
    simpa only [hv', inter_eq_self_of_subset_right (singleton_subset_iff.mpr hz)]
      using hP.inter ha (measurableSet_singleton (0 : E)) v
  have hCv : P (cutoff K (W.base s)) v = 0 := by
    have := DFunLike.congr_fun (hP.orthogonal hc ha hdis) v
    rwa [mul_apply_eq_comp, hAv, zero_apply] at this
  have hfix : P (cutoff K (W.base s)) v = v := by
    refine nested_fixed (fun x ↦ ?_) (fun x ↦ ?_) (hid (W.base s))
      (h₂.trans_lt hlt) (h₁.trans_lt hlt) ?_
    · rw [hP.inter hc hc, inter_self]
    · rw [add_apply, hP.inter hc hc, inter_self, hP.inter ha hc,
        disjoint_iff_inter_eq_empty.mp hdis.symm, hP.empty, zero_apply, add_zero]
    · rw [add_apply, hCv, hAv, zero_add]
  exact hv (hfix.symm.trans hCv)

#print axioms ae_fiber_exchange
#print axioms opposite_face_of_stationary

end Slab
end KiwiLean.R403
