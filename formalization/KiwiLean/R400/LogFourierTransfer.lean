import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# R400: the logarithm derivative and its Fourier coefficients

On one turn along the imaginary axis, removing the winding term leaves a
periodic logarithm. Integration by parts gives D_n = n h_n off the constant
mode. The fundamental theorem of calculus gives the constant mode as the
integer winding. Winding evaluation, contour shifting and numerical bounds
are separate inputs or tasks.
-/

open Complex MeasureTheory intervalIntegral
open scoped Interval Topology

namespace KiwiLean.R400

private noncomputable def logPeriod : ℝ := 2 * Real.pi

private theorem logPeriod_pos : 0 < logPeriod := by unfold logPeriod; positivity

private theorem logPeriod_complex_ne : (logPeriod : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr logPeriod_pos.ne'

/-- The R400 Fourier normalization: average over one angular turn. -/
noncomputable def logFourierCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn logPeriod_pos f n

/-- This is the integral with the phase and normalizing denominator
used in the manuscript. -/
theorem logFourierCoeff_eq_integral (f : ℝ → ℂ) (n : ℤ) :
    logFourierCoeff f n =
      (∫ θ in (0 : ℝ)..2 * Real.pi, f θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) /
        ((2 * Real.pi : ℝ) : ℂ) := by
  unfold logFourierCoeff
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, smul_eq_mul]
  rw [one_div, div_eq_mul_inv]
  rw [mul_comm ((logPeriod : ℂ)⁻¹)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [fourier_coe_apply, sub_zero]
  have phase :
      2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) / (logPeriod : ℂ) =
        -(n : ℂ) * (θ : ℂ) * Complex.I := by
    unfold logPeriod
    push_cast
    have piNe : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [piNe]
  rw [phase, mul_comm]

theorem logFourierCoeff_zero_eq_mean (f : ℝ → ℂ) :
    logFourierCoeff f 0 = (∫ θ in (0 : ℝ)..2 * Real.pi, f θ) / ((2 * Real.pi : ℝ) : ℂ) := by
  simp [logFourierCoeff_eq_integral]

private theorem logFourierCoeff_const_mul (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    logFourierCoeff (fun x => c * f x) n = c * logFourierCoeff f n :=
  fourierCoeffOn.const_mul f c n logPeriod_pos

private theorem logFourierCoeff_sub (f g : ℝ → ℂ) (n : ℤ)
    (hf : ContinuousOn f [[0, logPeriod]]) (hg : ContinuousOn g [[0, logPeriod]]) :
    logFourierCoeff (fun x => f x - g x) n = logFourierCoeff f n - logFourierCoeff g n := by
  have kernel : Continuous (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) := by
    fun_prop
  simp only [logFourierCoeff_eq_integral, sub_mul]
  have fIntegrable : IntervalIntegrable
      (fun θ : ℝ => f θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (hf.mul kernel.continuousOn).intervalIntegrable
  have gIntegrable : IntervalIntegrable
      (fun θ : ℝ => g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (hg.mul kernel.continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_sub fIntegrable gIntegrable, sub_div]

private theorem logFourierCoeff_constant (c : ℂ) (n : ℤ) :
    logFourierCoeff (fun _ => c) n = if n = 0 then c else 0 := by
  by_cases zero : n = 0
  · subst n
    simp only [eq_self, ite_true, logFourierCoeff_zero_eq_mean,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    exact mul_div_cancel_left₀ _ logPeriod_complex_ne
  · have coeff := fourierCoeffOn_of_hasDerivAt logPeriod_pos zero
      (f := fun _ : ℝ => c) (f' := fun _ => 0)
      (fun θ _ => hasDerivAt_const θ c)
      (intervalIntegrable_const (c := (0 : ℂ)))
    change logFourierCoeff (fun _ => c) n = _ at coeff
    have vanishes : fourierCoeffOn logPeriod_pos (fun _ : ℝ => (0 : ℂ)) n = 0 := by
      simp [fourierCoeffOn_eq_integral]
    have value : logFourierCoeff (fun _ => c) n = 0 := by
      simpa only [vanishes, sub_self, mul_zero, sub_zero] using coeff
    simpa only [zero, ite_false] using value

/-- For a closed angular trace, dividing its angular derivative by i
multiplies its Fourier coefficients by n, including the zero mode. -/
theorem logFourierCoeff_closed_trace_derivative {trace slope : ℝ → ℂ}
    (closed : trace logPeriod = trace 0)
    (hasSlope : ∀ θ ∈ [[0, logPeriod]], HasDerivAt trace (Complex.I * slope θ) θ)
    (continuity : ContinuousOn slope [[0, logPeriod]]) (n : ℤ) :
    logFourierCoeff slope n = (n : ℂ) * logFourierCoeff trace n := by
  have integrable : IntervalIntegrable (fun θ => Complex.I * slope θ) volume 0 logPeriod :=
    (continuousOn_const.mul continuity).intervalIntegrable
  by_cases zero : n = 0
  · subst n
    have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt hasSlope integrable
    rw [closed, sub_self, intervalIntegral.integral_const_mul] at integral
    have integralZero : (∫ θ in (0 : ℝ)..logPeriod, slope θ) = 0 :=
      (mul_eq_zero.mp integral).resolve_left Complex.I_ne_zero
    have integralZero' : (∫ θ in (0 : ℝ)..2 * Real.pi, slope θ) = 0 := integralZero
    simp [logFourierCoeff_zero_eq_mean, integralZero']
  · have coeff := fourierCoeffOn_of_hasDerivAt logPeriod_pos zero hasSlope integrable
    change logFourierCoeff trace n = _ at coeff
    have derivCoeff : fourierCoeffOn logPeriod_pos (fun θ => I * slope θ) n =
        I * logFourierCoeff slope n := logFourierCoeff_const_mul slope I n
    simp only [closed, sub_self, mul_zero, zero_sub, sub_zero, Complex.ofReal_zero, derivCoeff] at coeff
    have nNe : (n : ℂ) ≠ 0 := by exact_mod_cast zero
    have piNe : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have simplify :
        1 / (-2 * (Real.pi : ℂ) * I * n) * -((logPeriod : ℂ) * (I * logFourierCoeff slope n)) =
           logFourierCoeff slope n / (n : ℂ) := by
      unfold logPeriod
      push_cast
      field_simp [piNe, Complex.I_ne_zero, nNe]
    have result : logFourierCoeff trace n = logFourierCoeff slope n / (n : ℂ) := by
      exact coeff.trans simplify
    exact ((eq_div_iff nNe).1 result).symm.trans (mul_comm _ _)

/-- Once the full logarithm's increment is removed, the constant Fourier
coefficient is the winding and each nonzero coefficient is n times the
corresponding periodic-log coefficient. -/
theorem logFourierCoeff_winding_and_modes {periodicLog D : ℝ → ℂ} (winding : ℤ)
    (closed : periodicLog logPeriod = periodicLog 0)
    (hasSlope : ∀ θ ∈ [[0, logPeriod]],
      HasDerivAt periodicLog (Complex.I * (D θ - (winding : ℂ))) θ)
    (continuity : ContinuousOn D [[0, logPeriod]]) (n : ℤ) :
    logFourierCoeff D n = (n : ℂ) * logFourierCoeff periodicLog n +
      if n = 0 then (winding : ℂ) else 0 := by
  have modes := logFourierCoeff_closed_trace_derivative closed hasSlope
    (continuity.sub (continuousOn_const (c := (winding : ℂ)))) n
  rw [logFourierCoeff_sub D (fun _ => (winding : ℂ)) n continuity continuousOn_const,
    logFourierCoeff_constant] at modes
  exact (sub_eq_iff_eq_add).1 modes

/-- The open vertical strip used by the lift. -/
def logStrip (width : ℝ) : Set ℂ := {z | |z.re| < width}

private theorem isOpen_logStrip (width : ℝ) : IsOpen (logStrip width) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

/-- The line on which the coefficients are measured. -/
def logAxis (θ : ℝ) : ℂ := (θ : ℂ) * Complex.I

private theorem logAxis_mem {width : ℝ} (positive : 0 < width) (θ : ℝ) :
    logAxis θ ∈ logStrip width := by
  simpa [logAxis, logStrip] using positive

/-- The actual logarithmic derivative A'/A, not a separately given function. -/
noncomputable def stripLogDerivative (A : ℂ → ℂ) (v : ℂ) : ℂ :=
  deriv A v / A v

/-- Differentiate the original exponential identity inside the open
strip, then cancel its nonzero exponential. -/
theorem stripLogDerivative_eq_deriv_log {width : ℝ} {A fullLog : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ fullLog (logStrip width))
    (represents : Set.EqOn (fun v => Complex.exp (fullLog v)) A (logStrip width))
    {v : ℂ} (inside : v ∈ logStrip width) :
    stripLogDerivative A v = deriv fullLog v := by
  have analyticAt := analytic v inside
  have locally : A =ᶠ[𝓝 v] fun z => Complex.exp (fullLog z) := by
    filter_upwards [(isOpen_logStrip width).mem_nhds inside] with z hz
    exact (represents hz).symm
  have expDerivative :=
    analyticAt.differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq locally
  rw [stripLogDerivative, expDerivative.deriv, ← represents inside]
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

/-- The periodic correction after removing the full logarithm's linear
term on the central line. -/
def stripPeriodicLog (fullLog : ℂ → ℂ) (winding : ℤ) (θ : ℝ) : ℂ :=
  fullLog (logAxis θ) - (winding : ℂ) * logAxis θ

/-- Actual analytic transfer for the Goldberg strip logarithm. In the two
cases of the manuscript winding=-t; determining that integer is a
separate argument, retained explicitly as the log-increment hypothesis. -/
theorem stripLogDerivative_fourier (width : ℝ) (positive : 0 < width) {A fullLog : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ fullLog (logStrip width))
    (represents : Set.EqOn (fun v => Complex.exp (fullLog v)) A (logStrip width))
    (winding : ℤ)
    (logIncrement : fullLog (logAxis logPeriod) =
      fullLog (logAxis 0) + (winding : ℂ) * logAxis logPeriod)
    (n : ℤ) :
    logFourierCoeff (stripLogDerivative A ∘ logAxis) n =
      (n : ℂ) * logFourierCoeff (stripPeriodicLog fullLog winding) n +
        if n = 0 then (winding : ℂ) else 0 := by
  have axisComplex (θ : ℝ) : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (θ : ℂ) := by
    simpa using (hasDerivAt_id (θ : ℂ)).mul_const Complex.I
  have axisReal (θ : ℝ) : HasDerivAt logAxis Complex.I θ :=
    (axisComplex θ).comp_ofReal
  have axisContinuous : Continuous logAxis := continuous_iff_continuousAt.2
    fun θ => (axisReal θ).continuousAt
  have dEq (θ : ℝ) : stripLogDerivative A (logAxis θ) = deriv fullLog (logAxis θ) :=
    stripLogDerivative_eq_deriv_log analytic represents (logAxis_mem positive θ)
  apply logFourierCoeff_winding_and_modes winding
  · unfold stripPeriodicLog
    rw [logIncrement]
    simp [logAxis]
  · intro θ _
    have stripDeriv : HasDerivAt fullLog (deriv fullLog (logAxis θ)) (logAxis θ) :=
      (analytic _ (logAxis_mem positive θ)).differentiableAt.hasDerivAt
    have along : HasDerivAt (fullLog ∘ logAxis) (deriv fullLog (logAxis θ) * Complex.I) θ :=
      (stripDeriv.comp (θ : ℂ) (axisComplex θ)).comp_ofReal
    have corrected := along.sub ((axisReal θ).const_mul (winding : ℂ))
    change HasDerivAt (stripPeriodicLog fullLog winding) _ θ at corrected
    rw [Function.comp_apply, dEq, mul_sub, mul_comm I _, mul_comm I _]
    exact corrected
  · have continuousD : Continuous (stripLogDerivative A ∘ logAxis) := by
      rw [show stripLogDerivative A ∘ logAxis = deriv fullLog ∘ logAxis from funext dEq]
      exact continuous_iff_continuousAt.2 (fun θ =>
        ((analytic _ (logAxis_mem positive θ)).deriv.continuousAt).comp (axisContinuous.continuousAt))
    exact continuousD.continuousOn

/-- The zero mode is literally the normalized integral of A'/A, and is
equal to the supplied integer log increment in full turns. -/
theorem stripLogDerivative_integral_zero_mode (width : ℝ) (positive : 0 < width)
    {A fullLog : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ fullLog (logStrip width))
    (represents : Set.EqOn (fun v => Complex.exp (fullLog v)) A (logStrip width))
    (winding : ℤ)
    (logIncrement : fullLog (logAxis logPeriod) =
      fullLog (logAxis 0) + (winding : ℂ) * logAxis logPeriod) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, stripLogDerivative A (logAxis θ)) /
      ((2 * Real.pi : ℝ) : ℂ) = (winding : ℂ) := by
  simpa [logFourierCoeff_zero_eq_mean, Function.comp_apply] using
    stripLogDerivative_fourier width positive analytic represents winding logIncrement 0

/-- If A closes after one turn, the given logarithm changes by an integer
multiple of the full angle. This does not choose a branch or compute the
particular integer for a theta expression. -/
theorem exists_integer_logIncrement {width : ℝ} (positive : 0 < width) {A fullLog : ℂ → ℂ}
    (represents : Set.EqOn (fun v => Complex.exp (fullLog v)) A (logStrip width))
    (closes : A (logAxis (2 * Real.pi)) = A (logAxis 0)) :
    ∃ winding : ℤ, fullLog (logAxis (2 * Real.pi)) =
      fullLog (logAxis 0) + (winding : ℂ) * logAxis (2 * Real.pi) := by
  have expCloses : Complex.exp (fullLog (logAxis (2 * Real.pi))) =
      Complex.exp (fullLog (logAxis 0)) :=
    (represents (logAxis_mem positive _)).trans (closes.trans (represents (logAxis_mem positive _)).symm)
  obtain ⟨winding, increment⟩ := Complex.exp_eq_exp_iff_exists_int.1 expCloses
  exact ⟨winding, by simpa [logAxis, Complex.ofReal_mul] using increment⟩

end KiwiLean.R400
