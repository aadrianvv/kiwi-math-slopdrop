module

public import KiwiLean.R400.FourierStrip
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# A normalization theorem for two-variable theta functions

The vertical Euler shift and the real/imaginary decomposition of the
other period give the recurrence c_(j+1) = exp((2j+1)L) c_j. Thus an
entire function with the two theta shift laws is determined by the
coefficient c_0, hence by one nonzero normalization value.
-/

namespace KiwiLean.R400.ThetaUniqueness

open StripFourier Set Filter
noncomputable section

/-- The auxiliary theta variable is the logarithm of the second
Jacobi product argument, with actual additive period 2πi. -/
def EntirePeriodic (F : ℂ → ℂ) : Prop :=
  Function.Periodic F ((period : ℂ) * Complex.I)

def ThetaShift (L : ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, F (w + 2 * L) = Complex.exp (-L - w) * F w

private theorem demodulated_periodic {F : ℂ → ℂ} (periodic : EntirePeriodic F) (n : ℤ) :
    EntirePeriodic (demodulate F n) := by
  intro w
  have phase : Complex.exp (-(n : ℂ) * ((period : ℂ) * Complex.I)) = 1 := by
    have periodComplex : (period : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
      unfold period
      push_cast
      rfl
    rw [periodComplex, ← Int.cast_neg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  simp only [demodulate, periodic w, mul_add, Complex.exp_add, phase, mul_one]

private theorem wholePlane_verticalIntegral (F : ℂ → ℂ) (entire : Differentiable ℂ F)
    (periodic : EntirePeriodic F) (n : ℤ) (x : ℝ) :
    verticalIntegral F n x = verticalIntegral F n 0 := by
  let g := demodulate F n
  let corner : ℂ := ⟨x, period⟩
  have gHolo : Differentiable ℂ g := by
    apply entire.fun_mul
    fun_prop
  have cauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 corner
    gHolo.differentiableOn
  have equation :
      (∫ y : ℝ in 0..x, g (y : ℂ)) - (∫ y : ℝ in 0..x, g (point y period)) +
        Complex.I * verticalIntegral F n x - Complex.I * verticalIntegral F n 0 = 0 := by
    simpa only [corner, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul,
      add_zero, smul_eq_mul, point, verticalIntegral, g] using cauchy
  have horizontal :
      (∫ y : ℝ in 0..x, g (y : ℂ)) = ∫ y : ℝ in 0..x, g (point y period) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact (demodulated_periodic periodic n (y : ℂ)).symm
  rw [horizontal, sub_self, zero_add, ← mul_sub] at equation
  exact sub_eq_zero.mp ((mul_eq_zero.mp equation).resolve_left Complex.I_ne_zero)

/-- The same Fourier coefficient on a vertically shifted line through
any point of the whole plane. -/
theorem coefficient_translateComplex (F : ℂ → ℂ) (entire : Differentiable ℂ F)
    (periodic : EntirePeriodic F) (n : ℤ) (a : ℂ) :
    (∫ θ : ℝ in 0..period, demodulate F n (a + point 0 θ)) = verticalIntegral F n 0 := by
  let g : ℝ → ℂ := fun θ => demodulate F n (point a.re θ)
  have hg : Function.Periodic g period := by
    intro θ
    have step : point a.re (θ + period) = point a.re θ + (period : ℂ) * Complex.I := by
      unfold point
      push_cast
      ring
    change demodulate F n (point a.re (θ + period)) = demodulate F n (point a.re θ)
    rw [step]
    exact demodulated_periodic periodic n (point a.re θ)
  have entry (θ : ℝ) : a + point 0 θ = point a.re (θ + a.im) := by
    conv_lhs => rw [← Complex.re_add_im a]
    unfold point
    push_cast
    ring
  simp_rw [entry]
  change (∫ θ : ℝ in 0..period, g (θ + a.im)) = _
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period a.im]
  exact (hg.intervalIntegral_add_eq a.im 0).trans <| by
    rw [zero_add]
    exact wholePlane_verticalIntegral F entire periodic n a.re

/-- The quasi-periodicity in the second direction forces the exact
relation between adjacent exponential coefficients. -/
theorem coefficient_recurrence (L : ℂ) (F : ℂ → ℂ) (entire : Differentiable ℂ F)
    (periodic : EntirePeriodic F) (quasi : ThetaShift L F) (n : ℤ) :
    coefficient F (n + 1) = Complex.exp ((2 * (n : ℂ) + 1) * L) * coefficient F n := by
  have shift := coefficient_translateComplex F entire periodic n (2 * L)
  let E : ℂ := Complex.exp (-(2 * (n : ℂ) + 1) * L)
  have integrand (θ : ℝ) :
      demodulate F n ((2 * L) + point 0 θ) = E * demodulate F (n + 1) (point 0 θ) := by
    rw [add_comm, demodulate, quasi, demodulate]
    have expEq :
        Complex.exp (-L - point 0 θ) * Complex.exp (-(n : ℂ) * (point 0 θ + 2 * L)) =
          E * Complex.exp (-((n + 1 : ℤ) : ℂ) * point 0 θ) := by
      unfold E
      rw [← Complex.exp_add, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    calc
      _ = F (point 0 θ) * (Complex.exp (-L - point 0 θ) *
          Complex.exp (-(n : ℂ) * (point 0 θ + 2 * L))) := by ring
      _ = _ := by rw [expEq]; ring
  simp_rw [integrand] at shift
  rw [intervalIntegral.integral_const_mul] at shift
  have eq : E * coefficient F (n + 1) = coefficient F n := by
    unfold coefficient coefficientAt verticalIntegral
    rw [← mul_div_assoc]
    congr 1
  have EInv : E⁻¹ = Complex.exp ((2 * (n : ℂ) + 1) * L) := by
    unfold E
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [← EInv, ← eq]
  exact (inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _).symm

private theorem all_coefficients_zero_of_zeroMode (L : ℂ) (F : ℂ → ℂ)
    (entire : Differentiable ℂ F) (periodic : EntirePeriodic F) (quasi : ThetaShift L F)
    (zeroMode : coefficient F 0 = 0) : ∀ n : ℤ, coefficient F n = 0 := by
  intro n
  induction n using Int.induction_on with
  | zero => exact zeroMode
  | succ n ih =>
    rw [coefficient_recurrence L F entire periodic quasi, ih, mul_zero]
  | pred n ih =>
    have step := coefficient_recurrence L F entire periodic quasi (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at step
    exact ((mul_eq_zero.mp step.symm).resolve_left (Complex.exp_ne_zero _))

private theorem period_pos : 0 < period := by unfold period; positivity

local instance : Fact (0 < period) := ⟨period_pos⟩

private theorem trace_periodic (F : ℂ → ℂ) (periodic : EntirePeriodic F) :
    Function.Periodic (fun θ : ℝ => F (point 0 θ)) period := by
  intro θ
  have step : point 0 (θ + period) = point 0 θ + (period : ℂ) * Complex.I := by
    unfold point
    push_cast
    ring
  change F (point 0 (θ + period)) = F (point 0 θ)
  rw [step]
  exact periodic _

private theorem central_zero (F : ℂ → ℂ) (entire : Differentiable ℂ F)
    (periodic : EntirePeriodic F) (zeroes : ∀ n, coefficient F n = 0)
    (θ : ℝ) : F (point 0 θ) = 0 := by
  let trace : C(AddCircle period, ℂ) :=
    ⟨(trace_periodic F periodic).lift, by
      unfold Function.Periodic.lift
      exact (show Continuous (fun θ : ℝ => F (point 0 θ)) from
        entire.continuous.comp (by unfold point; fun_prop)).quotient_lift _⟩
  have traceAt (a : ℝ) : trace (a : AddCircle period) = F (point 0 a) := rfl
  have char (a : ℝ) (n : ℤ) :
      (@fourier period n) (a : AddCircle period) =
        Complex.exp ((a : ℂ) * Complex.I * (n : ℂ)) := by
    rw [fourier_coe_apply]
    unfold period
    push_cast
    congr 1
    have nonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have coef (n : ℤ) : fourierCoeff (trace : AddCircle period → ℂ) n = coefficient F n := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    have integral :
        (∫ a : ℝ in 0..period, (@fourier period (-n)) (a : AddCircle period) •
          trace (a : AddCircle period)) = verticalIntegral F n 0 := by
      unfold verticalIntegral
      apply intervalIntegral.integral_congr
      intro a _
      change (@fourier period (-n)) (a : AddCircle period) • trace (a : AddCircle period) =
        demodulate F n (point 0 a)
      rw [char, traceAt, smul_eq_mul, demodulate, mul_comm]
      congr 2
      unfold point
      push_cast
      ring
    rw [integral]
    simp [coefficient, coefficientAt, Complex.real_smul, div_eq_mul_inv, mul_comm]
  have hs : Summable (fourierCoeff (trace : AddCircle period → ℂ)) := by
    change Summable (fun m : ℤ => fourierCoeff (trace : AddCircle period → ℂ) m)
    simpa only [coef, zeroes] using (summable_zero : Summable fun _ : ℤ => (0 : ℂ))
  have reproduced := has_pointwise_sum_fourier_series_of_summable hs (θ : AddCircle period)
  have constant : HasSum (fun _ : ℤ => (0 : ℂ)) (F (point 0 θ)) := by
    simpa only [coef, zeroes, zero_smul, traceAt] using reproduced
  exact constant.unique hasSum_zero

private theorem coefficient_shifted_function (F : ℂ → ℂ) (entire : Differentiable ℂ F)
    (periodic : EntirePeriodic F) (a : ℂ) (n : ℤ) :
    coefficient (fun w => F (a + w)) n = Complex.exp ((n : ℂ) * a) * coefficient F n := by
  have eq (θ : ℝ) :
      demodulate (fun w => F (a + w)) n (point 0 θ) =
        Complex.exp ((n : ℂ) * a) * demodulate F n (a + point 0 θ) := by
    unfold demodulate
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  unfold coefficient coefficientAt verticalIntegral
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, coefficient_translateComplex F entire periodic n a]
  exact mul_div_assoc (Complex.exp ((n : ℂ) * a)) (verticalIntegral F n 0) (period : ℂ)

private theorem zero_of_zeroMode (L : ℂ) (F : ℂ → ℂ)
    (entire : Differentiable ℂ F) (periodic : EntirePeriodic F) (quasi : ThetaShift L F)
    (zeroMode : coefficient F 0 = 0) : ∀ z, F z = 0 := by
  intro z
  let a : ℂ := z.re
  let A : ℂ → ℂ := fun w => F (a + w)
  have Aentire : Differentiable ℂ A := entire.comp (by fun_prop)
  have Aperiodic : EntirePeriodic A := by
    intro w
    change F (a + (w + (period : ℂ) * Complex.I)) = F (a + w)
    rw [← add_assoc]
    exact periodic (a + w)
  have Azeros (n : ℤ) : coefficient A n = 0 := by
    change coefficient (fun w : ℂ => F (a + w)) n = 0
    rw [coefficient_shifted_function F entire periodic,
      all_coefficients_zero_of_zeroMode L F entire periodic quasi zeroMode, mul_zero]
  have h := central_zero A Aentire Aperiodic Azeros z.im
  change F (a + point 0 z.im) = 0 at h
  simpa only [a, point, Complex.ofReal_zero, zero_add, Complex.re_add_im] using h

private theorem coefficient_sub_mul (F G : ℂ → ℂ) (f : Differentiable ℂ F)
    (g : Differentiable ℂ G) (c : ℂ) (n : ℤ) :
    coefficient (fun w => F w - c * G w) n = coefficient F n - c * coefficient G n := by
  unfold coefficient coefficientAt verticalIntegral
  have factor (θ : ℝ) :
      demodulate (fun w => F w - c * G w) n (point 0 θ) =
        demodulate F n (point 0 θ) - c * demodulate G n (point 0 θ) := by
    unfold demodulate
    ring
  simp_rw [factor]
  have fContinuous := f.continuous
  have gContinuous := g.continuous
  have intF : IntervalIntegrable (fun θ : ℝ => demodulate F n (point 0 θ))
      MeasureTheory.volume 0 period := by
    apply Continuous.intervalIntegrable
    unfold demodulate point
    fun_prop
  have intG : IntervalIntegrable (fun θ : ℝ => c * demodulate G n (point 0 θ))
      MeasureTheory.volume 0 period := by
    apply Continuous.intervalIntegrable
    unfold demodulate point
    fun_prop
  rw [intervalIntegral.integral_sub intF intG, intervalIntegral.integral_const_mul, sub_div, mul_div_assoc]

/-- One nonzero normalization value identifies two entire functions
satisfying the same two theta shift laws. -/
theorem unique_of_same_normalization (L w₀ : ℂ) (F G : ℂ → ℂ)
    (f : Differentiable ℂ F) (g : Differentiable ℂ G)
    (pf : EntirePeriodic F) (pg : EntirePeriodic G)
    (qf : ThetaShift L F) (qg : ThetaShift L G)
    (agrees : F w₀ = G w₀) (nonzero : G w₀ ≠ 0) : F = G := by
  have g0 : coefficient G 0 ≠ 0 := by
    intro h
    exact nonzero (zero_of_zeroMode L G g pg qg h w₀)
  let c := coefficient F 0 / coefficient G 0
  let H : ℂ → ℂ := fun w => F w - c * G w
  have hH : Differentiable ℂ H := f.sub (g.const_mul c)
  have pH : EntirePeriodic H := by intro w; simp [H, pf w, pg w]
  have qH : ThetaShift L H := by
    intro w
    simp only [H, qf w, qg w]
    ring
  have h0 : coefficient H 0 = 0 := by
    change coefficient (fun w : ℂ => F w - c * G w) 0 = 0
    rw [coefficient_sub_mul F G f g c 0]
    unfold c
    rw [div_mul_cancel₀ _ g0, sub_self]
  have vanish (w : ℂ) : F w = c * G w := sub_eq_zero.mp (zero_of_zeroMode L H hH pH qH h0 w)
  have c1 : c = 1 := by
    have hc : c * G w₀ = 1 * G w₀ := by rw [← vanish, agrees, one_mul]
    exact mul_right_cancel₀ nonzero hc
  funext w
  rw [vanish, c1, one_mul]

end
end KiwiLean.R400.ThetaUniqueness
