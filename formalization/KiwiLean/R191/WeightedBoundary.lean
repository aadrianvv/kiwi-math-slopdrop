import KiwiLean.R191.R191Fourier

/-! R191 §1: the imaginary-axis identity for the weighted transform.
The frequency scaling accounts for mathlib's use of the character with phase
minus two pi. We use integral squares throughout. -/

noncomputable section

open MeasureTheory Set Filter FourierTransform Module Complex
open scoped Topology RealInnerProductSpace Real ComplexConjugate

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {h : E → ℝ} {f : E → ℂ}

/-- Weighted transform at a complex parameter. The value at 1 is the
operator in (3); on the imaginary axis the weight is a phase. -/
def weightedLaplace (K : Set E) (h : E → ℝ) (f : E → ℂ) (z : ℂ) (ξ : E) : ℂ :=
  ∫ x in K, Complex.exp (z * ((⟪x, ξ⟫ - h ξ : ℝ) : ℂ)) * f x

theorem weightedLaplace_imag (hK : MeasurableSet K) (h : E → ℝ) (f : E → ℂ)
    (u : ℝ) (ξ : E) :
    weightedLaplace K h f (u * I) ξ =
      Complex.exp ((-u * h ξ : ℝ) * I) * 𝓕 (K.indicator f) ((-u / (2 * π)) • ξ) := by
  rw [weightedLaplace, Real.fourier_eq', ← integral_indicator hK, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Set.indicator_mul_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [real_inner_smul_right]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem norm_weightedLaplace_imag (hK : MeasurableSet K) (h : E → ℝ) (f : E → ℂ)
    (u : ℝ) (ξ : E) :
    ‖weightedLaplace K h f (u * I) ξ‖ =
      ‖𝓕 (K.indicator f) ((-u / (2 * π)) • ξ)‖ := by
  rw [weightedLaplace_imag hK, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Sharp imaginary-axis identity with the Jacobian and no residual constants. -/
theorem weightedLaplace_imag_sq (hK : IsCompact K) (h : E → ℝ)
    (hf : MemLp f 2 (volume.restrict K)) {u : ℝ} (hu : u ≠ 0) :
    Integrable (fun ξ => ‖weightedLaplace K h f (u * I) ξ‖ ^ 2) ∧
    |u| ^ finrank ℝ E * (∫ ξ, ‖weightedLaplace K h f (u * I) ξ‖ ^ 2) =
      (2 * π) ^ finrank ℝ E * ∫ x in K, ‖f x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have h₂ : MemLp (K.indicator f) 2 :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hf
  have h₁ : Integrable (K.indicator f) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hf.integrable (by norm_num))
  obtain ⟨hint, hfour⟩ := Kiwi.R191.fourier_sq_integral h₁ h₂
  have heq : (∫ x, ‖K.indicator f x‖ ^ 2) = ∫ x in K, ‖f x‖ ^ 2 := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [hx]
  have hc : -u / (2 * π) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) (by positivity)
  simp_rw [norm_weightedLaplace_imag hK.measurableSet]
  refine ⟨hint.comp_smul hc, ?_⟩
  rw [Measure.integral_comp_smul volume (fun ξ => ‖𝓕 (K.indicator f) ξ‖ ^ 2),
    hfour, heq, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [abs_inv, abs_pow, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π),
    ← inv_pow, ← mul_pow, inv_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hu)]

section Pairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Cauchy–Schwarz in integral-square form for scalar pairings. -/
theorem integral_pair_sq_le {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * conj (g x) ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hsq {v : X → ℂ} (hv : MemLp v 2 μ) :
      ‖hv.toLp‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
    apply Complex.ofReal_injective
    have eq : ((‖hv.toLp‖ ^ 2 : ℝ) : ℂ) = inner ℂ hv.toLp hv.toLp := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
      rfl
    rw [eq, L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have heq : (∫ x, f x * conj (g x) ∂μ) = inner ℂ hg.toLp hf.toLp := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
    rfl
  rw [heq, ← hsq hf, ← hsq hg, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

end Pairing

theorem continuous_weightedLaplace (hK : IsCompact K) (hh : Continuous h)
    (hs : ∀ x ∈ K, ∀ ξ, ⟪x, ξ⟫ ≤ h ξ)
    (hf : MemLp f 2 (volume.restrict K)) {z : ℂ} (hz : 0 ≤ z.re) :
    Continuous (weightedLaplace K h f z) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  unfold weightedLaplace
  refine continuous_of_dominated ?_ ?_ (hf.integrable (by norm_num)).norm ?_
  · intro ξ
    exact (show Continuous (fun x => Complex.exp (z * ((⟪x, ξ⟫ - h ξ : ℝ) : ℂ))) by
      fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro ξ
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.exp_le_one_iff, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr (hs x hx ξ))
  · exact Eventually.of_forall fun x => by fun_prop

theorem memLpOn_weightedLaplace {B : Set E} (hB : IsCompact B)
    (hK : IsCompact K) (hh : Continuous h)
    (hs : ∀ x ∈ K, ∀ ξ, ⟪x, ξ⟫ ≤ h ξ)
    (hf : MemLp f 2 (volume.restrict K)) {z : ℂ} (hz : 0 ≤ z.re) :
    MemLp (weightedLaplace K h f z) 2 (volume.restrict B) := by
  have hc := continuous_weightedLaplace hK hh hs hf hz
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_compact hB)

/-- Pair the imaginary-axis identity with an arbitrary L² test on a compact
set. The zero frequency has zero weight in positive dimension. -/
theorem weightedLaplace_boundary_pair {B : Set E} {g : E → ℂ}
    (hd : 0 < finrank ℝ E) (hB : IsCompact B) (hK : IsCompact K) (hh : Continuous h)
    (hs : ∀ x ∈ K, ∀ ξ, ⟪x, ξ⟫ ≤ h ξ)
    (hf : MemLp f 2 (volume.restrict K)) (hg : MemLp g 2 (volume.restrict B)) (u : ℝ) :
    |u| ^ finrank ℝ E * ‖∫ ξ in B, weightedLaplace K h f (u * I) ξ * conj (g ξ)‖ ^ 2 ≤
      ((2 * π) ^ finrank ℝ E * ∫ x in K, ‖f x‖ ^ 2) * ∫ ξ in B, ‖g ξ‖ ^ 2 := by
  by_cases hu : u = 0
  · rw [hu, abs_zero, zero_pow hd.ne', zero_mul]
    positivity
  obtain ⟨hint, heq⟩ := weightedLaplace_imag_sq hK h hf hu
  rw [← heq, mul_assoc]
  have hL := memLpOn_weightedLaplace hB hK hh hs hf (z := u * I) (by simp)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (integral_pair_sq_le hL hg).trans ?_
  exact mul_le_mul_of_nonneg_right
    (setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)

#print axioms weightedLaplace_imag_sq
#print axioms weightedLaplace_boundary_pair
end KiwiLean.R191
