import KiwiLean.R400.CircleFourierCoefficients
import KiwiLean.R400.CircleDegreeBalance
import KiwiLean.R400.FourierStrip

/-!
# R400 §4: the analytic logarithm inherits the exact positive Fourier modes

Factor every inside root as a power of the circle variable times
1−root/z. The signed degree cancels the winding in the corrected circle
logarithm. The surviving normalized factors contribute only nonpositive
modes, and two continuous logarithms of the same function differ only
by a constant. What remains in every positive mode is exactly the
Cauchy coefficient of the analytic logarithm in the disk.
-/

open Complex Metric MeasureTheory Polynomial
open scoped BigOperators Topology

namespace KiwiLean.R400

/-- The angle normalization is precisely the existing strip Fourier
coefficient on the central vertical line. -/
theorem angleCoefficient_eq_stripCoefficient (D : ℂ → ℂ) (n : ℕ) :
    angleCoefficient (fun θ => D ((θ : ℂ) * I)) n = StripFourier.coefficient D (n : ℤ) := by
  simp [angleCoefficient, StripFourier.coefficient, StripFourier.coefficientAt,
    StripFourier.verticalIntegral, StripFourier.period, StripFourier.demodulate,
    StripFourier.point, mul_assoc]

private theorem weightedAngle_integrable {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) :
    IntervalIntegrable (fun θ => f θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * I))
      volume 0 (2 * Real.pi) := by
  have weight : Continuous (fun θ : ℝ => Complex.exp (-(n : ℂ) * (θ : ℂ) * I)) := by fun_prop
  exact (hf.mul weight).intervalIntegrable _ _

private theorem angleCoefficient_add_apply {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (n : ℕ) :
    angleCoefficient (fun θ => f θ + g θ) n = angleCoefficient f n + angleCoefficient g n := by
  simp_rw [angleCoefficient, add_mul]
  rw [intervalIntegral.integral_add (weightedAngle_integrable hf n) (weightedAngle_integrable hg n),
    add_div]

private theorem angleCoefficient_sub_apply {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (n : ℕ) :
    angleCoefficient (fun θ => f θ - g θ) n = angleCoefficient f n - angleCoefficient g n := by
  simp_rw [angleCoefficient, sub_mul]
  rw [intervalIntegral.integral_sub (weightedAngle_integrable hf n) (weightedAngle_integrable hg n),
    sub_div]

private theorem angleCoefficient_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (continuous : ∀ i ∈ s, Continuous (f i)) (n : ℕ) :
    angleCoefficient (fun θ => ∑ i ∈ s, f i θ) n = ∑ i ∈ s, angleCoefficient (f i) n := by
  simp_rw [angleCoefficient, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun i hi => weightedAngle_integrable (continuous i hi) n),
    Finset.sum_div]

private theorem normalizedCircleArg_slitPlane {R : ℝ} (positive : 0 < R) {a : ℂ}
    (inside : ‖a‖ < R) (θ : ℝ) :
    1 - a / circleMap 0 R θ ∈ Complex.slitPlane := by
  have normBound : ‖a / circleMap 0 R θ‖ < 1 := by
    rw [norm_div, norm_circleMap_zero, abs_of_pos positive]
    exact (div_lt_one positive).2 inside
  have reBound := (abs_le.1 (Complex.abs_re_le_norm (a / circleMap 0 R θ))).2
  apply Complex.mem_slitPlane_iff.2
  left
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private theorem continuous_normalizedCircleLog {R : ℝ} (positive : 0 < R) {a : ℂ}
    (inside : ‖a‖ < R) : Continuous (fun θ => Complex.log (1 - a / circleMap 0 R θ)) := by
  have inner : Continuous (fun θ => 1 - a / circleMap 0 R θ) :=
    continuous_const.sub
      (continuous_const.div (continuous_circleMap 0 R) (fun _ => circleMap_ne_center positive.ne'))
  exact continuous_iff_continuousAt.2 (fun θ =>
    ContinuousAt.comp (f := fun u : ℝ => 1 - a / circleMap 0 R u)
      (analyticAt_clog (normalizedCircleArg_slitPlane positive inside θ)).continuousAt
      inner.continuousAt)

variable {ι κ : Type*}

/-- After a known winding is removed, the actual positive circle
coefficients coincide with the Taylor coefficients of L, multiplied by
the corresponding power of the radius. This needs the actual nodal
factorization and an actual continuous corrected log, not only an
estimate on a sequence of putative coefficients. -/
theorem angleCoefficient_of_corrected_nodal_log {R : ℝ} (positive : 0 < R)
    (zeros : Finset ι) (zeroNode : ι → ℂ) (poles : Finset κ) (poleNode : κ → ℂ)
    (zerosInside : ∀ i ∈ zeros, ‖zeroNode i‖ < R)
    (polesInside : ∀ i ∈ poles, ‖poleNode i‖ < R)
    {L M correctedLog : ℂ → ℂ} (winding : ℤ)
    (analyticL : AnalyticOnNhd ℂ L (closedBall 0 R))
    (continuousLog : Continuous (fun θ : ℝ => correctedLog ((θ : ℂ) * I)))
    (factorization : ∀ θ : ℝ, M (circleMap 0 R θ) =
      Complex.exp (L (circleMap 0 R θ)) * (Lagrange.nodal zeros zeroNode).eval (circleMap 0 R θ) /
        (Lagrange.nodal poles poleNode).eval (circleMap 0 R θ))
    (represents : ∀ θ : ℝ, Complex.exp (correctedLog ((θ : ℂ) * I)) =
      Complex.exp (-(winding : ℂ) * ((θ : ℂ) * I)) * (circleMap 0 R θ * M (circleMap 0 R θ)))
    (windingCount : (1 : ℤ) + (zeros.card : ℤ) - (poles.card : ℤ) = winding)
    {n : ℕ} (positiveMode : 0 < n) :
    StripFourier.coefficient correctedLog (n : ℤ) =
      (R : ℂ) ^ n * (iteratedDeriv n L 0 / (n.factorial : ℂ)) := by
  classical
  let axial (θ : ℝ) := L (circleMap 0 R θ)
  let logZeros (θ : ℝ) := ∑ i ∈ zeros, Complex.log (1 - zeroNode i / circleMap 0 R θ)
  let logPoles (θ : ℝ) := ∑ i ∈ poles, Complex.log (1 - poleNode i / circleMap 0 R θ)
  let radialConstant : ℂ := (winding : ℂ) * Complex.log (R : ℂ)
  let candidate (θ : ℝ) := axial θ + radialConstant + logZeros θ - logPoles θ
  have axialCont : Continuous axial := by
    apply continuous_iff_continuousAt.2
    intro θ
    exact (analyticL _ (circleMap_mem_closedBall 0 positive.le θ)).continuousAt.comp
      (continuous_circleMap 0 R).continuousAt
  have zerosCont : Continuous logZeros :=
    continuous_finsetSum zeros (fun i hi => continuous_normalizedCircleLog positive (zerosInside i hi))
  have polesCont : Continuous logPoles :=
    continuous_finsetSum poles (fun i hi => continuous_normalizedCircleLog positive (polesInside i hi))
  have candidateCont : Continuous candidate :=
    ((axialCont.add continuous_const).add zerosCont).sub polesCont
  have expNormalizedPower (θ : ℝ) : Complex.exp radialConstant =
      Complex.exp (-(winding : ℂ) * ((θ : ℂ) * I)) *
        (circleMap 0 R θ * (circleMap 0 R θ) ^ zeros.card / (circleMap 0 R θ) ^ poles.card) := by
    have expCircle : Complex.exp (Complex.log (R : ℂ) + (θ : ℂ) * I) = circleMap 0 R θ := by
      rw [Complex.exp_add, Complex.exp_log (ofReal_ne_zero.mpr positive.ne'), circleMap_zero]
    have expPower :
        Complex.exp ((winding : ℂ) * (Complex.log (R : ℂ) + (θ : ℂ) * I)) =
          circleMap 0 R θ * (circleMap 0 R θ) ^ zeros.card / (circleMap 0 R θ) ^ poles.card := by
      rw [← windingCount]
      push_cast
      rw [sub_mul, add_mul, one_mul, Complex.exp_sub, Complex.exp_add,
        Complex.exp_nat_mul, Complex.exp_nat_mul, expCircle]
    unfold radialConstant
    rw [← expPower, ← Complex.exp_add]
    congr 1
    ring
  have expRoots (θ : ℝ) : Complex.exp (logZeros θ) =
      ∏ i ∈ zeros, (1 - zeroNode i / circleMap 0 R θ) := by
    unfold logZeros
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl (fun i hi => Complex.exp_log
      (Complex.slitPlane_ne_zero (normalizedCircleArg_slitPlane positive (zerosInside i hi) θ)))
  have expPoles (θ : ℝ) : Complex.exp (logPoles θ) =
      ∏ i ∈ poles, (1 - poleNode i / circleMap 0 R θ) := by
    unfold logPoles
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl (fun i hi => Complex.exp_log
      (Complex.slitPlane_ne_zero (normalizedCircleArg_slitPlane positive (polesInside i hi) θ)))
  have candidateExp (θ : ℝ) : Complex.exp (candidate θ) =
      Complex.exp (correctedLog ((θ : ℂ) * I)) := by
    have zNonzero : circleMap 0 R θ ≠ 0 := circleMap_ne_center positive.ne'
    have polesNonzero : (∏ i ∈ poles, (1 - poleNode i / circleMap 0 R θ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi =>
        Complex.slitPlane_ne_zero (normalizedCircleArg_slitPlane positive (polesInside i hi) θ)
    unfold candidate axial
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, expNormalizedPower, expRoots, expPoles,
      represents, factorization, nodal_eval_eq_power_mul_normalized zeros zeroNode zNonzero,
      nodal_eval_eq_power_mul_normalized poles poleNode zNonzero]
    field_simp [zNonzero, polesNonzero]
  let offset : ℂ := correctedLog 0 - candidate 0
  have logEq : (fun θ : ℝ => correctedLog ((θ : ℂ) * I)) =
      fun θ => candidate θ + offset := by
    funext θ
    have increments := angle_log_increment_eq continuousLog candidateCont
      (fun φ => (candidateExp φ).symm) θ
    simp only [ofReal_zero, zero_mul] at increments
    unfold offset
    linear_combination increments
  have rootModeZero : angleCoefficient logZeros n = 0 := by
    unfold logZeros
    rw [angleCoefficient_sum_apply zeros _ (fun i hi =>
      continuous_normalizedCircleLog positive (zerosInside i hi)) n]
    exact Finset.sum_eq_zero fun i hi =>
      angleCoefficient_normalizedRootLog_eq_zero positive (zerosInside i hi) positiveMode
  have poleModeZero : angleCoefficient logPoles n = 0 := by
    unfold logPoles
    rw [angleCoefficient_sum_apply poles _ (fun i hi =>
      continuous_normalizedCircleLog positive (polesInside i hi)) n]
    exact Finset.sum_eq_zero fun i hi =>
      angleCoefficient_normalizedRootLog_eq_zero positive (polesInside i hi) positiveMode
  rw [← angleCoefficient_eq_stripCoefficient, logEq, angleCoefficient_add_apply candidateCont
    continuous_const, angleCoefficient_const_eq_zero offset positiveMode, add_zero]
  have axialRadialCont : Continuous (fun θ => axial θ + radialConstant) :=
    axialCont.add continuous_const
  have numeratorCont : Continuous (fun θ => axial θ + radialConstant + logZeros θ) :=
    axialRadialCont.add zerosCont
  unfold candidate
  rw [angleCoefficient_sub_apply numeratorCont polesCont n,
    angleCoefficient_add_apply axialRadialCont zerosCont n,
    angleCoefficient_add_apply (g := fun _ => radialConstant) axialCont continuous_const n,
    rootModeZero, poleModeZero,
    angleCoefficient_const_eq_zero radialConstant positiveMode, add_zero, add_zero, sub_zero]
  exact angleCoefficient_holomorphic_circle positive analyticL n

/-- Equivalently, the Taylor coefficient is the positive strip mode
times the corresponding inverse-radius power, as in (7)–(8). -/
theorem taylorCoefficient_eq_inv_radius_pow_mul_strip {D L : ℂ → ℂ} {R : ℝ}
    (positive : 0 < R) (n : ℕ)
    (mode : StripFourier.coefficient D (n : ℤ) =
      (R : ℂ) ^ n * (iteratedDeriv n L 0 / (n.factorial : ℂ))) :
    iteratedDeriv n L 0 / (n.factorial : ℂ) =
      ((R : ℂ)⁻¹) ^ n * StripFourier.coefficient D (n : ℤ) := by
  rw [mode, inv_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr positive.ne')), one_mul]

end KiwiLean.R400
