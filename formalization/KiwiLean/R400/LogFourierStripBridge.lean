import KiwiLean.R400.FourierStrip
import KiwiLean.R400.LogFourierTransfer

/-!
# R400: identify the log-transfer coefficients with the strip certificates

Both strands use the same normalized angular integral, before imposing
any contour decay or coefficient bounds. This module makes the handoff
between them definitional up to the Mathlib Fourier normalization lemma.
-/

namespace KiwiLean.R400

/-- The coefficient used for the contour and numerical table is exactly
the one used by the log differentiation and winding calculation. -/
theorem logFourierCoeff_eq_stripCoefficient (F : ℂ → ℂ) (n : ℤ) :
    logFourierCoeff (F ∘ logAxis) n = StripFourier.coefficient F n := by
  rw [logFourierCoeff_eq_integral]
  simp only [StripFourier.coefficient, StripFourier.coefficientAt, StripFourier.verticalIntegral,
    StripFourier.demodulate, StripFourier.point, StripFourier.period, logAxis,
    Function.comp_apply, Complex.ofReal_zero, zero_add, mul_assoc]

/-- The positive and negative Fourier modes of the logarithmic derivative,
and its zero coefficient, in the exact contour/table interface. -/
theorem stripCoefficient_logDerivative_fourier (width : ℝ) (positive : 0 < width)
    {A fullLog : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ fullLog (logStrip width))
    (represents : Set.EqOn (fun v => Complex.exp (fullLog v)) A (logStrip width))
    (winding : ℤ)
    (logIncrement : fullLog (logAxis (2 * Real.pi)) =
      fullLog (logAxis 0) + (winding : ℂ) * logAxis (2 * Real.pi))
    (n : ℤ) :
    StripFourier.coefficient (stripLogDerivative A) n =
      (n : ℂ) * StripFourier.coefficient (fun v => fullLog v - (winding : ℂ) * v) n +
        if n = 0 then (winding : ℂ) else 0 := by
  rw [← logFourierCoeff_eq_stripCoefficient, ← logFourierCoeff_eq_stripCoefficient]
  exact stripLogDerivative_fourier width positive analytic represents winding logIncrement n

/-- Rigidity of the integer mode: an interval bound smaller than one
around -t identifies the exact value. This keeps the numerical error
premise visible instead of rounding a real or complex coefficient. -/
theorem stripCoefficient_zero_eq_neg_of_error (width : ℝ) (positive : 0 < width)
    {A fullLog : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ fullLog (logStrip width))
    (represents : Set.EqOn (fun v => Complex.exp (fullLog v)) A (logStrip width))
    (closes : A (logAxis (2 * Real.pi)) = A (logAxis 0))
    (t : ℤ) (error : ‖StripFourier.coefficient (stripLogDerivative A) 0 + (t : ℂ)‖ < 1) :
    StripFourier.coefficient (stripLogDerivative A) 0 = -(t : ℂ) := by
  obtain ⟨winding, increment⟩ := exists_integer_logIncrement positive represents closes
  have exactMode : StripFourier.coefficient (stripLogDerivative A) 0 = (winding : ℂ) := by
    simpa using stripCoefficient_logDerivative_fourier width positive analytic represents winding increment 0
  rw [exactMode, ← Int.cast_add, Complex.norm_intCast, ← Int.cast_abs] at error
  have small : |winding + t| < 1 := by exact_mod_cast error
  have wint : winding = -t := (eq_neg_of_add_eq_zero_left (Int.abs_lt_one_iff.1 small))
  rw [exactMode, wint, Int.cast_neg]

end KiwiLean.R400
