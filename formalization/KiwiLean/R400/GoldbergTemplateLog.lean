import KiwiLean.R400.GoldbergStripLift
import KiwiLean.R400.PeriodicStripLog
import KiwiLean.R400.FourierStripHandoff
import KiwiLean.R400.LiftPCellCaps

/-!
# R400: actual A, D and the winding-corrected holomorphic logarithm

The theta product formula makes A analytic and nonzero on the whole
template strip. The checked D sample formulas and full contour strip
bound identify the integer winding as exactly −t. Thus the usable
periodic H and its Fourier coefficient transfer are derived, not
supplied to the majorant or the later contradiction.
-/

set_option autoImplicit false

namespace KiwiLean.R400.GoldbergTemplateLog

open Set Filter
open scoped Topology
open JacobiProduct JacobiGoldberg StripAmplitude ThetaLambdaLaw
open IntervalReplay SampleD StripDeckPeriod StripChart ModularLogDerivative
open StripFourier FourierCheck LaurentCauchy
noncomputable section

def actualA (t : ℕ) (ell : ℝ) : ℂ → ℂ := sourceA t thetaLambda (exactAlpha t ell)
def actualD (t : ℕ) (ell : ℝ) : ℂ → ℂ := sourceD t thetaLambda ell

theorem targetHalfWidth_eq_sourceWidth {ell : ℝ} (ellPos : 0 < ell) :
    targetHalfWidth ell = sourceWidth ell := by
  unfold targetHalfWidth sourceWidth
  field_simp [ellPos.ne', Real.pi_ne_zero]

private theorem theta_analytic {t : ℕ} {z : ℂ} (inside : z ∈ upper) :
    AnalyticAt ℂ (thetaSeries t) z := by
  have d : DifferentiableOn ℂ (thetaSeries t) upper :=
    fun _ hv => (GoldbergThetaDuplication.thetaSeries_differentiableAt t hv).differentiableWithinAt
  exact d.analyticAt (isOpen_upper.mem_nhds inside)

private theorem actualA_derivative_form (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    {v : ℂ} (inside : v ∈ sourceStrip ell) :
    actualA t ell v = thetaAConstant t *
      (deriv (tauCurve (exactAlpha t ell)) v * (thetaSeries t (tauCurve (exactAlpha t ell) v)) ^ 4) := by
  have inUpper := tauCurve_upper t h hc inside
  have denom := tau_denominator_ne inUpper
  rw [actualA, sourceA_eq_thetaA t thetaLambda thetaLambdaData denom inUpper,
    (tauCurve_hasDerivAt (exactAlpha t ell) v denom).deriv]
  rfl

theorem actualA_analyticOnNhd (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5) :
    AnalyticOnNhd ℂ (actualA t ell) (sourceStrip ell) := by
  intro z hz
  have tauAnalytic := tauCurve_analyticAt t h hc hz
  have thetaAlong := (theta_analytic (t := t) (tauCurve_upper t h hc hz)).comp tauAnalytic
  have formula : AnalyticAt ℂ (fun v => thetaAConstant t *
      (deriv (tauCurve (exactAlpha t ell)) v * (thetaSeries t (tauCurve (exactAlpha t ell) v)) ^ 4)) z :=
    analyticAt_const.mul (tauAnalytic.deriv.mul (thetaAlong.pow 4))
  apply formula.congr
  filter_upwards [(isOpen_sourceStrip ell).mem_nhds hz] with v hv
  exact (actualA_derivative_form t h hc hv).symm

private theorem actualA_ne_zero (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    {z : ℂ} (inside : z ∈ sourceStrip ell) : actualA t ell z ≠ 0 := by
  have inUpper := tauCurve_upper t h hc inside
  have denom := tau_denominator_ne inUpper
  have alpha : exactAlpha t ell ≠ 0 := by
    have ellPos := ell_pos h hc
    have signNZ : ((caseSign t : ℤ) : ℝ) ≠ 0 := by by_cases ht : t = 1 <;> simp [caseSign, ht]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero signNZ ellPos.ne') Real.pi_ne_zero))
  have sqrtNZ : (Real.sqrt 6 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have derivative : deriv (tauCurve (exactAlpha t ell)) z ≠ 0 := by
    rw [(tauCurve_hasDerivAt (exactAlpha t ell) z denom).deriv]
    unfold exactDerivative
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) Complex.I_ne_zero) sqrtNZ) alpha)
      (Complex.exp_ne_zero _)) (mul_ne_zero denom denom)
  have core : thetaSeries t (tauCurve (exactAlpha t ell) z) ≠ 0 := by
    rw [jacobiSeriesIdentity t inUpper]
    exact thetaProduct_ne_zero t inUpper
  have phase : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have c : thetaAConstant t ≠ 0 := by
    unfold thetaAConstant
    split
    · exact neg_ne_zero.mpr phase
    · exact phase
  rw [actualA_derivative_form t h hc inside]
  exact mul_ne_zero c (mul_ne_zero derivative (pow_ne_zero 4 core))

private theorem actualA_periodic (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    {z : ℂ} (inside : z ∈ sourceStrip ell) :
    actualA t ell (z + verticalStep) = actualA t ell z :=
  sourceA_vertical t h hc inside

theorem actualD_replay_samples (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5) :
    AgreesWithReplaySamples (actualD t ell) t ell := by
  intro j hj
  have jlo : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have jhi : (j : ℝ) < 24 := by exact_mod_cast Finset.mem_range.mp hj
  have alo : -Real.pi ≤ fourierSampleAngle24 j := by
    unfold fourierSampleAngle24
    linarith [mul_nonneg Real.pi_pos.le jlo]
  have ahi : fourierSampleAngle24 j ≤ Real.pi := by
    unfold fourierSampleAngle24
    linarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr jhi.le)]
  have center : point 0 (fourierSampleAngle24 j) ∈ centralRectangle := by
    refine ⟨?_, ?_⟩
    · change |(point 0 (fourierSampleAngle24 j)).re| ≤ width
      simp only [point, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, abs_zero]
      norm_num [width]
    · simpa [point, Complex.add_im, Complex.mul_im] using abs_le.mpr ⟨alo, ahi⟩
  rw [actualD, sourceD_agrees_series t thetaLambda thetaLambdaData h hc center]
  have arg : point 0 (fourierSampleAngle24 j) = Complex.I * (angle (signedSample j) : ℂ) := by
    have theta : fourierSampleAngle24 j = angle (signedSample j) := by
      unfold fourierSampleAngle24 angle signedSample
      push_cast
      ring
    rw [theta]
    simp [point, mul_comm]
  rw [arg, seriesFormula_at_sample]
  rfl

/-- All actual D/H inputs for LaurentStrictReadout, together with the
exact winding sign and the exponential relation for the true A. -/
theorem exists_actual_template_log (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    (lengthAccepted : checkLengthBracket = .ok true)
    {boxes : List Rectangle} (tableAccepted : checkFourierCase t = .ok boxes) :
    ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (logStrip (targetHalfWidth ell)) ∧
      (∀ v ∈ logStrip (targetHalfWidth ell), H (v + (period : ℂ) * Complex.I) = H v) ∧
      EqOn (fun v => Complex.exp (((-(t : ℤ)) : ℂ) * v + H v)) (actualA t ell)
        (logStrip (targetHalfWidth ell)) ∧
      DifferentiableOn ℂ (actualD t ell) closedStrip ∧
      VerticallyPeriodic (actualD t ell) ∧ PointwiseStripBound (actualD t ell) ∧
      AgreesWithReplaySamples (actualD t ell) t ell ∧
      ∀ n : ℤ, n ≠ 0 → coefficient (actualD t ell) n = (n : ℂ) * coefficient H n := by
  have hp := ell_pos h hc
  have same : logStrip (targetHalfWidth ell) = sourceStrip ell := by
    rw [targetHalfWidth_eq_sourceWidth hp]
    rfl
  have tangent : 0 < targetHalfWidth ell := by
    unfold targetHalfWidth
    positivity
  have aanalytic : AnalyticOnNhd ℂ (actualA t ell) (logStrip (targetHalfWidth ell)) :=
    same ▸ actualA_analyticOnNhd t h hc
  have anz : ∀ v ∈ logStrip (targetHalfWidth ell), actualA t ell v ≠ 0 :=
    fun _ hv => actualA_ne_zero t h hc (same ▸ hv)
  have ap : ∀ v ∈ logStrip (targetHalfWidth ell),
      actualA t ell (v + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = actualA t ell v :=
    fun _ hv => actualA_periodic t h hc (same ▸ hv)
  obtain ⟨winding, H, ha, hp', repr, formula⟩ :=
    exists_holomorphic_periodic_log_with_fourier tangent aanalytic anz ap
  obtain ⟨dHolo, dPeriod⟩ := stripLogDerivative_regular_closedStrip
    (targetHalfWidth_gt_checkedWidth h hc) aanalytic anz ap
  have pointwise : PointwiseStripBound (actualD t ell) := sourceD_bound_unconditional_period t h hc
  have samples := actualD_replay_samples t h hc
  have dEq : stripLogDerivative (actualA t ell) = actualD t ell := rfl
  rw [dEq] at formula
  have d0 : coefficient (actualD t ell) 0 = (winding : ℂ) := by
    simpa using formula 0
  have integer : winding = -(t : ℤ) :=
    winding_of_pointwiseStrip t h hc lengthAccepted tableAccepted (actualD t ell) dHolo
      dPeriod pointwise samples winding d0
  subst winding
  have repr' : EqOn (fun v => Complex.exp (((-(t : ℤ)) : ℂ) * v + H v))
      (actualA t ell) (logStrip (targetHalfWidth ell)) := by simpa only [Int.cast_neg] using repr
  refine ⟨H, ha, hp', repr', dHolo, dPeriod, pointwise, samples, ?_⟩
  intro n hn
  simpa only [ite_eq_right hn, add_zero] using formula n

end
end KiwiLean.R400.GoldbergTemplateLog
