import KiwiLean.R400.LaurentStrip
import KiwiLean.R400.StripModeElimination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# R400 (5): exact angular coefficients on arbitrary interior lines

The coefficient bound approaches the genuine source half-width, which
is slightly larger than the fixed 1.8 numerical strip. Consequently the
contour identity here uses only its actual interior rectangle and never
extends the lift to the boundary.
-/

set_option autoImplicit false

open Complex Set MeasureTheory
open scoped Interval Topology ComplexConjugate

namespace KiwiLean.R400.LaurentCauchy

open StripFourier (period point coefficient coefficientAt demodulate verticalIntegral)

noncomputable section

private theorem marginPeriod_pos : 0 < period := by unfold period; positivity

private theorem point_real (x y : ℝ) : (point x y).re = x := by
  simp [point, Complex.mul_re]

private theorem inside_rectangle {a x y : ℝ} (positive : 0 < a) (hx : |x| < a)
    (between : y ∈ Set.uIcc 0 x) : |y| < a := by
  obtain ⟨low, high⟩ := abs_lt.mp hx
  change min 0 x ≤ y ∧ y ≤ max 0 x at between
  exact abs_lt.mpr ⟨(lt_min (by linarith) low).trans_le between.1,
    between.2.trans_lt (max_lt positive high)⟩

private theorem shifted_demodulate_eq (F : ℂ → ℂ) (z : ℂ)
    (periodic : F (z + (period : ℂ) * Complex.I) = F z) (n : ℤ) :
    demodulate F n (z + (period : ℂ) * Complex.I) = demodulate F n z := by
  have turnOne : Complex.exp (-(n : ℂ) * ((period : ℂ) * Complex.I)) = 1 := by
    have periodComplex : (period : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
      unfold period
      push_cast
      rfl
    rw [periodComplex, ← Int.cast_neg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  simp only [demodulate, periodic, mul_add, Complex.exp_add, turnOne, mul_one]

/-- The same coefficient integral may move to any strictly interior line
of the actual analytic periodic strip. -/
theorem coefficientAt_eq_center_openStrip {a : ℝ} (positive : 0 < a) (F : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ F (logStrip a))
    (periodic : ∀ z ∈ logStrip a, F (z + (period : ℂ) * Complex.I) = F z)
    (n : ℤ) (x : ℝ) (inside : |x| < a) :
    coefficientAt F n x = coefficient F n := by
  let g := demodulate F n
  let corner : ℂ := ⟨x, period⟩
  have expHolo : Differentiable ℂ (fun z : ℂ => Complex.exp (-(n : ℂ) * z)) := by fun_prop
  have gHolo : DifferentiableOn ℂ g (logStrip a) :=
    analytic.differentiableOn.mul expHolo.differentiableOn
  have rectangle : (Set.uIcc (0 : ℂ).re corner.re ×ℂ Set.uIcc (0 : ℂ).im corner.im) ⊆ logStrip a := by
    intro z hz
    exact inside_rectangle positive inside hz.1
  have cauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 corner
    (gHolo.mono rectangle)
  have eq :
      (∫ y : ℝ in 0..x, g (y : ℂ)) - (∫ y : ℝ in 0..x, g (point y period)) +
        Complex.I * verticalIntegral F n x - Complex.I * verticalIntegral F n 0 = 0 := by
    simpa only [corner, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul,
      add_zero, smul_eq_mul, point, verticalIntegral, g] using cauchy
  have integration :
      (∫ y : ℝ in 0..x, g (y : ℂ)) = ∫ y : ℝ in 0..x, g (point y period) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have included : (y : ℂ) ∈ logStrip a := by
      change |(y : ℂ).re| < a
      rw [Complex.ofReal_re]
      exact inside_rectangle positive inside hy
    exact (shifted_demodulate_eq F _ (periodic _ included) n).symm
  rw [integration, sub_self, zero_add, ← mul_sub] at eq
  have sides := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left Complex.I_ne_zero)
  simp only [coefficient, coefficientAt, sides]

/-- Convert ordinary angular coefficients on a vertical line to its
demodulated contour coefficient and exact real exponential. -/
theorem angular_vertical_eq (F : ℂ → ℂ) (n : ℤ) (x : ℝ) :
    logFourierCoeff (fun theta => F (point x theta)) n =
      Complex.exp ((n : ℂ) * (x : ℂ)) * coefficientAt F n x := by
  rw [logFourierCoeff_eq_integral]
  change ((∫ theta in 0..period, F (point x theta) *
      Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I)) / (period : ℂ)) = _
  unfold coefficientAt verticalIntegral
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  change F (point x theta) * Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I) =
    Complex.exp ((n : ℂ) * (x : ℂ)) * demodulate F n (point x theta)
  unfold demodulate
  rw [point, mul_add, Complex.exp_add]
  have prod : Complex.exp ((n : ℂ) * (x : ℂ)) * Complex.exp (-(n : ℂ) * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  calc
    _ = (Complex.exp ((n : ℂ) * (x : ℂ)) * Complex.exp (-(n : ℂ) * (x : ℂ))) *
      (F ((x : ℂ) + (theta : ℂ) * Complex.I) * Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I)) := by
        simp only [prod, one_mul]
    _ = _ := by rw [← mul_assoc (-(n : ℂ)) (theta : ℂ) Complex.I]; ring

private theorem conj_logFourierCoeff (f : ℝ → ℂ) (n : ℤ) :
    logFourierCoeff (fun theta => conj (f theta)) n = conj (logFourierCoeff f (-n)) := by
  rw [logFourierCoeff_eq_integral, logFourierCoeff_eq_integral, map_div₀, Complex.conj_ofReal]
  have conj_integral (g : ℝ → ℂ) :
      conj (∫ theta in (0 : ℝ)..2 * Real.pi, g theta) =
        ∫ theta in (0 : ℝ)..2 * Real.pi, conj (g theta) := by
    simp only [intervalIntegral, integral_conj, map_sub]
  rw [conj_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  simp only [map_mul, ← Complex.exp_conj, Int.cast_neg, map_neg, map_intCast,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

private theorem logFourierCoeff_add_continuous {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    logFourierCoeff (fun theta => f theta + g theta) n =
      logFourierCoeff f n + logFourierCoeff g n := by
  rw [logFourierCoeff_eq_integral, logFourierCoeff_eq_integral, logFourierCoeff_eq_integral]
  simp only [add_mul]
  have phase : Continuous (fun theta : ℝ => Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I)) := by
    fun_prop
  have fi : IntervalIntegrable (fun theta : ℝ => f theta *
      Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (hf.mul phase).intervalIntegrable _ _
  have gi : IntervalIntegrable (fun theta : ℝ => g theta *
      Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (hg.mul phase).intervalIntegrable _ _
  rw [intervalIntegral.integral_add fi gi, add_div]

private theorem logFourierCoeff_scale (w : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    logFourierCoeff (fun theta => w * f theta) n = w * logFourierCoeff f n := by
  rw [logFourierCoeff_eq_integral, logFourierCoeff_eq_integral]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem logFourierCoeff_constant (w : ℂ) (n : ℤ) :
    logFourierCoeff (fun _ => w) n = if n = 0 then w else 0 := by
  rw [logFourierCoeff_eq_integral]
  by_cases zero : n = 0
  · subst n
    simp only [Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, ite_true]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_comm,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) Real.pi_pos).ne')]
  · rw [ite_eq_right zero, div_eq_zero_iff]
    left
    have integrals : (∫ θ in (0 : ℝ)..2 * Real.pi,
        w * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have nz : -(n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast zero)) I_ne_zero
      have coeff := integral_exp_mul_complex (a := 0) (b := (2 * Real.pi : ℝ)) nz
      have term (theta : ℝ) : -(n : ℂ) * (theta : ℂ) * Complex.I = (-(n : ℂ) * Complex.I) * theta := by ring
      simp_rw [term]
      rw [coeff]
      have turn : Complex.exp (-(n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have phase : -(n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
            ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
        rw [phase, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [turn]
      simp
    exact integrals

/-- The positive index of the real part mixes the two exact conjugate
signed coefficients, with the necessary factor of one half. -/
theorem logFourierCoeff_realPart {f : ℝ → ℂ} (cont : Continuous f) (n : ℤ) :
    logFourierCoeff (fun theta => ((f theta).re : ℂ)) n =
      (logFourierCoeff f n + conj (logFourierCoeff f (-n))) / 2 := by
  have pointwise (theta : ℝ) : ((f theta).re : ℂ) =
      (1 / 2 : ℂ) * (f theta + conj (f theta)) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [pointwise]
  have conjCont : Continuous (fun theta => conj (f theta)) := continuous_conj.comp cont
  rw [logFourierCoeff_scale, logFourierCoeff_add_continuous cont conjCont, conj_logFourierCoeff]
  ring

/-- An angular Fourier mode of a nonnegative real function is at most
its literal real mean. -/
theorem norm_logFourierCoeff_nonnegative (g : ℝ → ℝ) (nonnegative : ∀ theta, 0 ≤ g theta)
    (n : ℤ) : ‖logFourierCoeff (fun theta => (g theta : ℂ)) n‖ ≤
      (logFourierCoeff (fun theta => (g theta : ℂ)) 0).re := by
  rw [logFourierCoeff_eq_integral, logFourierCoeff_zero_eq_mean, norm_div, Complex.norm_real,
    intervalIntegral.integral_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) Real.pi_pos.le)
  have exactNorm (theta : ℝ) :
      ‖(g theta : ℂ) * Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I)‖ = g theta := by
    rw [norm_mul, Complex.norm_of_nonneg (nonnegative theta), Complex.norm_exp]
    have phase : (-(n : ℂ) * (theta : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [phase, Real.exp_zero, mul_one]
  have normLe := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun theta : ℝ => (g theta : ℂ) * Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I))
    (show 0 ≤ 2 * Real.pi by positivity)
  simpa only [exactNorm] using normLe

/-- The two signed modes of the real part are charged together, using
the positive margin before discarding phase information. -/
theorem realPart_modeBound_of_margin {f : ℝ → ℂ} (cont : Continuous f)
    (mean : logFourierCoeff f 0 = 0) {M : ℝ} (margin : ∀ theta, 0 ≤ M - (f theta).re)
    {n : ℤ} (nz : n ≠ 0) :
    ‖logFourierCoeff f n + conj (logFourierCoeff f (-n))‖ ≤ 2 * M := by
  have reCont : Continuous (fun theta => ((f theta).re : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp cont)
  have negCont : Continuous (fun theta => -(1 : ℂ) * ((f theta).re : ℂ)) :=
    continuous_const.mul reCont
  have coefficientEq (k : ℤ) :
      logFourierCoeff (fun theta => ((M - (f theta).re : ℝ) : ℂ)) k =
        (if k = 0 then (M : ℂ) else 0) -
          (logFourierCoeff f k + conj (logFourierCoeff f (-k))) / 2 := by
    have rewriteFun : (fun theta => ((M - (f theta).re : ℝ) : ℂ)) =
        fun theta => (M : ℂ) + (-(1 : ℂ) * ((f theta).re : ℂ)) := by
      funext theta
      push_cast
      ring
    rw [rewriteFun, logFourierCoeff_add_continuous continuous_const negCont,
      logFourierCoeff_constant, logFourierCoeff_scale, logFourierCoeff_realPart cont]
    ring
  have bound := norm_logFourierCoeff_nonnegative (fun theta => M - (f theta).re) margin n
  rw [coefficientEq n, coefficientEq 0, ite_eq_right nz] at bound
  simp only [mean, zero_sub, norm_neg, norm_div, Complex.norm_ofNat, ite_true, neg_zero, map_zero,
    add_zero, zero_div, sub_zero, Complex.ofReal_re] at bound
  linarith


private theorem trace_continuous_open {a x : ℝ} (p : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ p (logStrip a)) (inside : |x| < a) :
    Continuous (fun theta => p (point x theta)) := by
  have tr : Continuous (point x) := by unfold point; fun_prop
  have onStrip : MapsTo (point x) Set.univ (logStrip a) := by
    intro theta _
    change |(point x theta).re| < a
    rwa [point_real]
  exact continuousOn_univ.mp (analytic.continuousOn.comp tr.continuousOn onStrip)

private theorem exp_signed_mode_real (j : ℤ) (x : ℝ) :
    Complex.exp ((j : ℂ) * (x : ℂ)) = (Real.exp ((j : ℝ) * x) : ℂ) := by
  rw [Complex.ofReal_exp]
  push_cast
  rfl

/-- Both interior source inequalities follow from nonnegativity of the
actual strip margin functions. The negative line uses the opposite
margin and the conjugate, not an assumed equality of signed modes. -/
theorem lift_fourier_interiorMargins {a b : ℝ} (aPos : 0 < a)
    (offset : ℂ) (p : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ p (logStrip a))
    (periodic : ∀ z ∈ logStrip a, p (z + (period : ℂ) * Complex.I) = p z)
    (zero : coefficient p 0 = 0)
    (inTarget : ∀ z ∈ logStrip a, |(shiftedLift offset p z).re| < b)
    {n : ℕ} (nPos : 0 < n) (x : ℝ) (xIn : x ∈ Set.Ioo 0 a) :
    let r := modeRadius n x
    let u := coefficient p (n : ℤ)
    let v := conj (coefficient p (-(n : ℤ)))
    ‖u + ((r ^ 2 : ℝ) : ℂ) * v‖ ≤ 2 * r * (b - x - offset.re) ∧
      ‖((r ^ 2 : ℝ) : ℂ) * u + v‖ ≤ 2 * r * (b - x + offset.re) := by
  intro r u v
  let fplus (theta : ℝ) := p (point x theta)
  let fminus (theta : ℝ) := -p (point (-x) theta)
  have xPlus : |x| < a := by rw [abs_of_pos xIn.1]; exact xIn.2
  have xMinus : |-x| < a := by rwa [abs_neg]
  have modeNZ : (n : ℤ) ≠ 0 := by exact_mod_cast nPos.ne'
  have angular (y : ℝ) (hy : |y| < a) (j : ℤ) :
      logFourierCoeff (fun theta => p (point y theta)) j =
        Complex.exp ((j : ℂ) * (y : ℂ)) * coefficient p j := by
    rw [angular_vertical_eq, coefficientAt_eq_center_openStrip aPos p analytic periodic j y hy]
  have fplusMode (j : ℤ) : logFourierCoeff fplus j =
      Complex.exp ((j : ℂ) * (x : ℂ)) * coefficient p j := angular x xPlus j
  have fminusMode (j : ℤ) : logFourierCoeff fminus j =
      -(Complex.exp ((j : ℂ) * ((-x : ℝ) : ℂ)) * coefficient p j) := by
    have eq : logFourierCoeff fminus j =
        (-1 : ℂ) * logFourierCoeff (fun theta => p (point (-x) theta)) j := by
      simpa only [fminus, neg_one_mul] using logFourierCoeff_scale (-1)
        (fun theta => p (point (-x) theta)) j
    rw [eq, angular (-x) xMinus, neg_one_mul]
  have marginPlus (theta : ℝ) : 0 ≤ b - x - offset.re - (fplus theta).re := by
    have inside : point x theta ∈ logStrip a := by
      change |(point x theta).re| < a
      rwa [point_real]
    have right := (abs_lt.mp (inTarget _ inside)).2
    simp only [shiftedLift, Complex.add_re, point_real] at right
    dsimp only [fplus]
    linarith
  have marginMinus (theta : ℝ) : 0 ≤ b - x + offset.re - (fminus theta).re := by
    have inside : point (-x) theta ∈ logStrip a := by
      change |(point (-x) theta).re| < a
      rwa [point_real]
    have left := (abs_lt.mp (inTarget _ inside)).1
    simp only [shiftedLift, Complex.add_re, point_real] at left
    simp only [fminus, Complex.neg_re]
    linarith
  have plusZero : logFourierCoeff fplus 0 = 0 := by rw [fplusMode, zero, mul_zero]
  have minusZero : logFourierCoeff fminus 0 = 0 := by rw [fminusMode, zero, mul_zero, neg_zero]
  have plus := realPart_modeBound_of_margin (f := fplus) (trace_continuous_open p analytic xPlus)
    plusZero marginPlus modeNZ
  have minus := realPart_modeBound_of_margin (f := fminus) (trace_continuous_open p analytic xMinus).neg
    minusZero marginMinus modeNZ
  have rPos : 0 < r := Real.exp_pos _
  have rNZ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rPos.ne'
  have expSmall : Complex.exp (-((n : ℤ) : ℂ) * (x : ℂ)) = (r : ℂ) := by
    simpa only [Int.cast_neg, Int.cast_natCast, r, modeRadius] using
      exp_signed_mode_real (-(n : ℤ)) x
  have expLarge : Complex.exp (((n : ℤ) : ℂ) * (x : ℂ)) = ((r : ℂ)⁻¹) := by
    rw [exp_signed_mode_real, ← Complex.ofReal_inv]
    unfold r modeRadius
    rw [← Real.exp_neg, neg_mul, neg_neg, Int.cast_natCast]
  have expMinusSmall :
      Complex.exp (((n : ℤ) : ℂ) * ((-x : ℝ) : ℂ)) = (r : ℂ) := by
    rw [← expSmall]
    congr 1
    push_cast
    ring
  have expMinusLarge :
      Complex.exp ((-(n : ℤ) : ℂ) * ((-x : ℝ) : ℂ)) = ((r : ℂ)⁻¹) := by
    rw [← expLarge]
    congr 1
    push_cast
    ring
  have plusEq : (r : ℂ) * (logFourierCoeff fplus (n : ℤ) +
      conj (logFourierCoeff fplus (-(n : ℤ)))) = u + ((r ^ 2 : ℝ) : ℂ) * v := by
    rw [fplusMode, fplusMode, expLarge, Int.cast_neg, expSmall]
    simp only [u, v, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    field_simp [rNZ]
  have minusEq : (-(r : ℂ)) * (logFourierCoeff fminus (n : ℤ) +
      conj (logFourierCoeff fminus (-(n : ℤ)))) = ((r ^ 2 : ℝ) : ℂ) * u + v := by
    rw [fminusMode, fminusMode, expMinusSmall, Int.cast_neg, expMinusLarge]
    simp only [u, v, map_neg, map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
    field_simp [rNZ]
    ring
  constructor
  · rw [← plusEq, norm_mul, Complex.norm_of_nonneg rPos.le]
    exact (mul_le_mul_of_nonneg_left plus rPos.le).trans_eq (by ring)
  · rw [← minusEq, norm_mul, norm_neg, Complex.norm_of_nonneg rPos.le]
    exact (mul_le_mul_of_nonneg_left minus rPos.le).trans_eq (by ring)

/-- Sharp symbolic source (5) in both signs from the actual periodic lift.
The only normalization is the zero Fourier mode of p; the original lift
need not extend to either edge of its strip. -/
theorem lift_pModes_boundary_bound {a b : ℝ} (aPos : 0 < a)
    (offset : ℂ) (p : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ p (logStrip a))
    (periodic : ∀ z ∈ logStrip a, p (z + (period : ℂ) * Complex.I) = p z)
    (zero : coefficient p 0 = 0)
    (inTarget : ∀ z ∈ logStrip a, |(shiftedLift offset p z).re| < b)
    {n : ℕ} (nPos : 0 < n) :
    let r := modeRadius n a
    ‖coefficient p (n : ℤ)‖ ≤
      2 * r * ((b-a-offset.re) + (b-a+offset.re) * r ^ 2) / (1-r ^ 4) ∧
    ‖coefficient p (-(n : ℤ))‖ ≤
      2 * r * ((b-a+offset.re) + (b-a-offset.re) * r ^ 2) / (1-r ^ 4) := by
  have lines (x : ℝ) (hx : x ∈ Set.Ioo 0 a) :=
    lift_fourier_interiorMargins aPos offset p analytic periodic zero inTarget nPos x hx
  simpa only [Complex.norm_conj] using signedModes_of_interiorMargins aPos nPos
    (fun x xIn => (lines x xIn).1) (fun x xIn => (lines x xIn).2)


end
end KiwiLean.R400.LaurentCauchy
