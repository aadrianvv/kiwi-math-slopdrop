import KiwiLean.R403Dilations
import KiwiLean.R403BandCompression

/-!
# R403: spectral smoothing by normalized physical dilations

The spectral density of a pulse is a probability density by Plancherel.
Under dilation the smoothed symbol becomes an integral against this fixed
density, with only the band indicator depending on scale. Dominated
convergence works pointwise away from the band frontier, including
arbitrary nonsmooth bands.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal Real
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {c : E → ℝ} {R : ℝ} {s : Set E}

def density (c : E → ℝ) (z : E) := ‖𝓕 (fun v ↦ (c v : ℂ)) z‖ ^ 2

lemma Pulse.density_continuous (h : Pulse c) : Continuous (density c) := by
  have hc : Continuous (𝓕 (fun v ↦ (c v : ℂ))) := Trace.classical_continuous h.integrable.ofReal
  unfold density
  fun_prop

lemma Pulse.density_unit (h : Pulse c) : Integrable (density c) ∧ (∫ z, density c z) = 1 := by
  let u := fun v ↦ (c v : ℂ)
  have hi : Integrable u := h.integrable.ofReal
  have hl : MemLp u 2 := by
    rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
    simpa only [u, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h.square
  let f := hl.toLp u
  have he : (fun z ↦ ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) z‖ ^ 2) =ᵐ[volume] density c :=
    (Trace.plancherel_repr f hi hl.coeFn_toLp).mono fun _ hz ↦ by simp only [hz]; rfl
  constructor
  · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (𝓕 f)).aestronglyMeasurable).mp
      (Lp.memLp (𝓕 f))).congr he
  · rw [← integral_congr_ae he, vector_integral, Lp.norm_fourier_eq, ← vector_integral,
      ← h.unit]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with v hv
    simp only [f, hv, u, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma fourier_dilation (c : E → ℝ) (hR : 0 < R) (ξ : E) :
    𝓕 (fun v ↦ (dilate c R v : ℂ)) ξ = (√(R ^ Module.finrank ℝ E) : ℂ) *
      𝓕 (fun v ↦ (c v : ℂ)) (R • ξ) := by
  let D := R ^ Module.finrank ℝ E
  let f (v : E) := wave (R • ξ) (-scale v) * (c v : ℂ)
  rw [fourier_wave, fourier_wave]
  calc
    _ = ∫ v, (↑(√D) : ℂ)⁻¹ * f (R⁻¹ • v) := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      have hw : wave (R • ξ) (-scale (R⁻¹ • v)) = wave ξ (-scale v) := by
        have hs : -scale (R⁻¹ • v) = R⁻¹ • -scale v := by
          rw [scale, scale, smul_comm (2 * π) R⁻¹, smul_neg]
        rw [wave, wave, hs, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          mul_inv_cancel₀ hR.ne', one_mul]
      simp only [dilate, f, D, hw, Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    _ = _ := by
      have hD : 0 < D := pow_pos hR _
      have hD' : (↑(√D) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hR.le,
        Complex.real_smul, ← mul_assoc]
      change (↑(√D) : ℂ)⁻¹ * ↑D * _ = ↑(√D) * _
      rw [show (D : ℂ) = (↑(√D) : ℂ) ^ 2 by rw [← Complex.ofReal_pow, Real.sq_sqrt hD.le],
        sq, ← mul_assoc, inv_mul_cancel₀ hD', one_mul]

lemma density_dilation (c : E → ℝ) (hR : 0 < R) (ξ : E) :
    density (dilate c R) ξ = R ^ Module.finrank ℝ E * density c (R • ξ) := by
  unfold density
  rw [fourier_dilation c hR, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (pow_nonneg hR.le _)]

lemma Pulse.smoothing_measurable (h : Pulse c) (η : Measure E) [SFinite η] :
    Measurable (smoothing η c) := by
  have hm : Continuous (Function.uncurry (fun t ξ ↦ density c (ξ - t))) :=
    h.density_continuous.comp (continuous_snd.sub continuous_fst)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma smoothing_dilation (c : E → ℝ) (hR : 0 < R) (hs : MeasurableSet s) (t : E) :
    smoothing (volume.restrict s) (dilate c R) t =
      ∫ z, s.indicator (1 : E → ℝ) (t + R⁻¹ • z) * density c z := by
  let f (v : E) := s.indicator (1 : E → ℝ) (t + v) * density c (R • v)
  change (∫ ξ in s, density (dilate c R) (ξ - t)) = _
  rw [← integral_indicator hs, ← integral_add_left_eq_self _ t]
  calc
    _ = ∫ v, R ^ Module.finrank ℝ E * f v := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      by_cases hv : t + v ∈ s
      · simp only [f, indicator_of_mem hv, Pi.one_apply, add_sub_cancel_left,
          density_dilation c hR, one_mul]
      · simp only [f, indicator_of_notMem hv, zero_mul, mul_zero]
    _ = ∫ z, f (R⁻¹ • z) := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hR.le, smul_eq_mul]
    _ = _ := by simp only [f, smul_inv_smul₀ hR.ne']

#print axioms Pulse.density_unit
#print axioms smoothing_dilation

end KiwiLean.R403.Transfer
