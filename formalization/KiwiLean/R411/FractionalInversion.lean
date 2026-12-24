import KiwiLean.R411.KernelFourier
import KiwiLean.R411.MultiplierNorm

/-! # Fourier inversion for the fractional test

Invert the weight first and use absolute integrability to interchange
frequency and position. Its vanishing on nonpositive arguments removes
the boundary term in the Fourier transform of the high mode.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter
open scoped Topology

variable {n : ℕ} {g : ℕ → ℝ → ℝ} {z t : ℝ}

/-- The common phase and multiplier for both endpoint orders. -/
noncomputable def fractionalPhase (z t v : ℝ) :=
  Complex.exp (I*v*t) * fractionalMultiplier z v

theorem fractionalPhase_norm (z t v : ℝ) :
    ‖fractionalPhase z t v‖ = ‖fractionalMultiplier z v‖ := by
  simp [fractionalPhase, Complex.norm_exp]

theorem fractionalPhase_integrable (hz : 0 < z) (t : ℝ) :
    Integrable (fractionalPhase z t) := by
  apply (fractionalMultiplier_integrable hz).1.norm.mono'
    (Measurable.aestronglyMeasurable (by unfold fractionalPhase fractionalMultiplier; fun_prop))
  exact Eventually.of_forall fun v => (fractionalPhase_norm z t v).le

theorem fractionalPhase_zero (hz : 0 < z) (ht : 0 ≤ t) :
    (∫ v, fractionalPhase z t v) = 0 := by
  have he := fractionalWeight_inversion hz (-t)
  rw [fractionalWeight_nonpos _ (neg_nonpos.mpr ht), Complex.ofReal_zero,
    Complex.real_smul] at he
  have hp : (((2*π : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simpa [fractionalPhase] using (mul_eq_zero.mp he.symm).resolve_left hp

theorem fractional_inversion {f : ℝ → ℝ} (hc : Continuous f) (hi : IntegrableOn f (Ioi 0))
    (hz : 0 < z) (ht : 0 ≤ t) :
    (((∫ y in Ioi (0 : ℝ), fractionalWeight z y * f (t+y)) : ℝ) : ℂ) =
      ((2*π : ℝ)⁻¹ : ℝ) • ∫ v, fractionalPhase z t v * halfFourier f v := by
  let F := fun (y v : ℝ) => Complex.exp (-I*v*(y-t : ℝ)) * fractionalMultiplier z v * f y
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    refine (hi.norm.mul_prod (fractionalMultiplier_integrable hz).1.norm).mono'
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry F fractionalMultiplier; fun_prop)) ?_
    filter_upwards with p
    simp only [Function.uncurry, F, norm_mul, norm_osc, one_mul, Complex.norm_real]
    exact (mul_comm _ _).le
  have he (v : ℝ) : (∫ y in Ioi (0 : ℝ), F y v) =
      fractionalPhase z t v * halfFourier f v := by
    rw [halfFourier, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold F fractionalPhase
    rw [ofReal_sub, show -I*v*((y : ℂ)-t) = I*v*t + -I*v*y by ring, Complex.exp_add]
    ring
  have hh : (∫ y in Ioi (0 : ℝ), fractionalWeight z y * f (t+y)) =
      ∫ y in Ioi (0 : ℝ), fractionalWeight z (y-t) * f y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [fractionalWeight_nonpos z (le_of_not_gt hy), zero_mul])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [fractionalWeight_nonpos z (sub_nonpos.mpr ((le_of_not_gt hy).trans ht)), zero_mul])]
    simpa using (integral_add_left_eq_self (fun y => fractionalWeight z (y-t) * f y) t)
  rw [hh, ← integral_complex_ofReal, ← show (fun v => ∫ y in Ioi (0 : ℝ), F y v) =
    (fun v => fractionalPhase z t v * halfFourier f v) from funext he,
    ← integral_integral_swap (f := F) hF, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [Complex.ofReal_mul, fractionalWeight_inversion hz, Complex.real_smul,
    Complex.real_smul, mul_assoc]
  unfold F
  rw [integral_mul_const]

theorem FundamentalSolution.fractional_low (hg : FundamentalSolution n g)
    (hz : 0 < z) (ht : 0 ≤ t) :
    (((∫ y in Ioi (0 : ℝ), fractionalWeight z y * g 0 (t+y)) : ℝ) : ℂ) =
      ((2*π : ℝ)⁻¹ : ℝ) • ∫ v, fractionalPhase z t v / complexDenom n (I*v) := by
  rw [fractional_inversion (hg.cont 0 (by omega)) (hg.integrable 0 (by omega)) hz ht]
  simp_rw [hg.fourier, mul_one_div]

theorem FundamentalSolution.fractional_high (hg : FundamentalSolution n g)
    (hz : 0 < z) (ht : 0 ≤ t) :
    (fractionalTest g n z t : ℂ) = ((2*π : ℝ)⁻¹ : ℝ) •
      ∫ v : ℝ, fractionalPhase z t v * ((I*v)^n / complexDenom n (I*v)) := by
  rw [fractionalTest, fractional_inversion (hg.cont n le_rfl) (hg.integrable n le_rfl) hz ht]
  have hi : Integrable (fun v : ℝ =>
      fractionalPhase z t v * ((I*v)^n / complexDenom n (I*v))) := by
    refine (fractionalPhase_integrable hz t).norm.mono'
      (Measurable.aestronglyMeasurable (by
        unfold fractionalPhase fractionalMultiplier complexDenom
        fun_prop)) ?_
    filter_upwards with v
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one
      (zero_lt_one.trans_le (complexDenom_norm_ge hg.pos v).1)).mpr
      (complexDenom_norm_ge hg.pos v).2)
  simp_rw [hg.fourier_high, mul_sub, mul_one]
  rw [integral_sub hi (fractionalPhase_integrable hz t), fractionalPhase_zero hz ht, sub_zero]

#print axioms FundamentalSolution.fractional_low
#print axioms FundamentalSolution.fractional_high

end KiwiLean.R411
