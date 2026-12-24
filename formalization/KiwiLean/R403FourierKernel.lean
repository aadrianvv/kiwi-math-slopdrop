import KiwiLean.R403PhysicalAngle
import KiwiLean.R403OrbitSignal

/-!
# R403: the physical kernel of the band projection

The norm squared of the restriction of a classical transform to a finite
band is a double integral with the band characteristic function. We keep
all support and integrability assumptions explicit.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal ComplexInnerProductSpace Classical Real ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {u : E → ℂ}
    {η : Measure E} [IsFiniteMeasure η]

lemma fourier_wave (u : E → ℂ) (ξ : E) :
    𝓕 u ξ = ∫ v, wave ξ (-scale v) * u v := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [wave, scale, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_neg_right,
    real_inner_smul_right, real_inner_comm ξ, mul_neg]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma conjugate_waves (t v w : E) :
    conj (wave t (scale v)) * wave t (scale w) = wave t (scale (w - v)) := by
  rw [← StationaryFormula.wave_neg, ← StationaryFormula.wave_add_right, scale_sub,
    sub_eq_neg_add]

lemma fourier_square (u : E → ℂ) (ξ : E) :
    conj (𝓕 u ξ) * 𝓕 u ξ =
      ∫ z : E × E, conj (u z.1) * wave ξ (-scale (z.2 - z.1)) * u z.2 := by
  rw [fourier_wave, ← integral_conj, Measure.volume_eq_prod E E,
    ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have he : wave ξ (-scale (z.2 - z.1)) =
      wave ξ (scale z.1) * wave ξ (-scale z.2) := by
    rw [scale_sub, neg_sub, sub_eq_add_neg, StationaryFormula.wave_add_right]
  simp only [map_mul, he, StationaryFormula.wave_neg, starRingEnd_self_apply]
  ring

lemma wave_pair_integrable (η : Measure E) [IsFiniteMeasure η] (hu : Integrable u) :
    Integrable (Function.uncurry (fun (ξ : E) (z : E × E) ↦
      conj (u z.1) * wave ξ (-scale (z.2 - z.1)) * u z.2)) (η.prod volume) := by
  have ha : AEStronglyMeasurable (fun z : E × E ↦ conj (u z.1)) volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable.comp_fst
  have hb : AEStronglyMeasurable (fun z : E × E ↦ u z.2) volume :=
    hu.aestronglyMeasurable.comp_snd
  have hc : Continuous (fun z : E × E × E ↦ wave z.1 (-scale (z.2.2 - z.2.1))) := by
    unfold wave scale
    fun_prop
  refine ((hu.norm.mul_prod hu.norm).comp_snd η).mono'
    ((ha.comp_snd.mul hc.aestronglyMeasurable).mul hb.comp_snd) ?_
  refine Eventually.of_forall fun ⟨ξ, v, w⟩ ↦ ?_
  simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_conj, StationaryFormula.norm_wave,
    mul_one, le_refl]

/-- Energy identity for a transform on a finite band. -/
theorem fourier_energy (η : Measure E) [IsFiniteMeasure η] (hu : Integrable u) :
    (∫ ξ, ‖𝓕 u ξ‖ ^ 2 ∂η) =
    RCLike.re (∫ z : E × E, conj (u z.1) * charFun η (-scale (z.2 - z.1)) * u z.2) := by
  have hi := wave_pair_integrable η hu
  have he : Integrable (fun ξ ↦ ∫ z : E × E, conj (u z.1) *
      wave ξ (-scale (z.2 - z.1)) * u z.2) η := hi.integral_prod_left
  calc
    _ = ∫ ξ, RCLike.re (∫ z : E × E, conj (u z.1) *
        wave ξ (-scale (z.2 - z.1)) * u z.2) ∂η := by
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [← fourier_square, mul_comm, ← RCLike.inner_apply, inner_self_eq_norm_sq]
    _ = _ := by
      rw [integral_re he, integral_integral_swap hi]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [integral_mul_const, integral_const_mul]
      rfl

/-- Modulating a window shifts the argument of its Fourier transform. -/
lemma wave_modulation (t ξ : E) (u : E → ℂ) :
    𝓕 (fun v ↦ wave t (scale v) * u v) ξ = 𝓕 u (ξ - t) := by
  rw [fourier_wave, fourier_wave]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  have he : wave (-t) (-scale v) = wave t (scale v) := by simp [wave]
  dsimp only
  rw [sub_eq_add_neg, StationaryFormula.wave_add, he, mul_assoc]

#print axioms fourier_energy
#print axioms wave_modulation

end KiwiLean.R403.Transfer
