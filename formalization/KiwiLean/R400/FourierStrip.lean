module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400 §5: contour shift and Fourier reconstruction

This is the analytic handoff from the pointwise strip cap to the coefficient
part of (9) and the sampling Fourier series. The pointwise bound on D itself
is retained as a premise.
-/

namespace KiwiLean.R400.StripFourier

open Complex Set Finset MeasureTheory
open scoped Interval

noncomputable section

def period : ℝ := 2 * Real.pi
def width : ℝ := 9 / 5

private theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos
private theorem width_pos : 0 < width := by norm_num [width]

local instance : Fact (0 < period) := ⟨period_pos⟩

def closedStrip : Set ℂ := {z | |z.re| ≤ width}

def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

def VerticallyPeriodic (D : ℂ → ℂ) : Prop :=
  ∀ z ∈ closedStrip, D (z + (period : ℂ) * Complex.I) = D z

def PointwiseStripBound (D : ℂ → ℂ) : Prop :=
  ∀ z ∈ closedStrip, ‖D z‖ ≤ 3000

private theorem point_re (x y : ℝ) : (point x y).re = x := by
  simp [point, Complex.mul_re]

def demodulate (D : ℂ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  D z * Complex.exp (-(n : ℂ) * z)

private theorem demodulate_periodic (D : ℂ → ℂ) (periodic : VerticallyPeriodic D)
    (n : ℤ) (z : ℂ) (inside : z ∈ closedStrip) :
    demodulate D n (z + (period : ℂ) * Complex.I) = demodulate D n z := by
  have exponent :
      Complex.exp (-(n : ℂ) * ((period : ℂ) * Complex.I)) = 1 := by
    have periodComplex : (period : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
      unfold period
      push_cast
      rfl
    rw [periodComplex, ← Int.cast_neg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  simp only [demodulate, periodic z inside, mul_add, Complex.exp_add, exponent, mul_one]

def verticalIntegral (D : ℂ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  ∫ theta in 0..period, demodulate D n (point x theta)

/-- Normalized Fourier integral on the vertical through x. The exponential
contains the real part x too, so a contour shift preserves this quantity. -/
def coefficientAt (D : ℂ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  verticalIntegral D n x / (period : ℂ)

def coefficient (D : ℂ → ℂ) (n : ℤ) : ℂ := coefficientAt D n 0

private theorem horizontal_inside (x y : ℝ) (bound : |x| ≤ width)
    (between : y ∈ Set.uIcc 0 x) : |y| ≤ width := by
  have h := abs_le.mp bound
  change min 0 x ≤ y ∧ y ≤ max 0 x at between
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr width_pos.le) h.1).trans between.1,
    between.2.trans (max_le width_pos.le h.2)⟩

/-- Periodicity cancels the two horizontal sides of the contour rectangle.
This works on either side of the central line without changing the sign of
the vertical integral. -/
theorem verticalIntegral_eq_center (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (n : ℤ) (x : ℝ) (bound : |x| ≤ width) :
    verticalIntegral D n x = verticalIntegral D n 0 := by
  let g := demodulate D n
  let corner : ℂ := ⟨x, period⟩
  have gHolo : DifferentiableOn ℂ g closedStrip := by
    have expHolo : Differentiable ℂ (fun z : ℂ => Complex.exp (-(n : ℂ) * z)) :=
      by fun_prop
    exact holo.mul expHolo.differentiableOn
  have rectangle :
      (Set.uIcc (0 : ℂ).re corner.re ×ℂ Set.uIcc (0 : ℂ).im corner.im) ⊆ closedStrip := by
    intro z hz
    have realBetween : z.re ∈ Set.uIcc 0 x := hz.1
    exact horizontal_inside x z.re bound realBetween
  have cauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 corner
    (gHolo.mono rectangle)
  have equation :
      (∫ y : ℝ in 0..x, g (y : ℂ)) - (∫ y : ℝ in 0..x, g (point y period)) +
        Complex.I * verticalIntegral D n x - Complex.I * verticalIntegral D n 0 = 0 := by
    simpa only [corner, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul,
      add_zero, smul_eq_mul, point, verticalIntegral, g] using cauchy
  have horizontal :
      (∫ y : ℝ in 0..x, g (y : ℂ)) = ∫ y : ℝ in 0..x, g (point y period) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have inside : (y : ℂ) ∈ closedStrip := horizontal_inside x y bound hy
    exact (demodulate_periodic D periodic n (y : ℂ) inside).symm
  rw [horizontal, sub_self, zero_add, ← mul_sub] at equation
  exact sub_eq_zero.mp ((mul_eq_zero.mp equation).resolve_left Complex.I_ne_zero)

theorem coefficientAt_eq_center (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (n : ℤ) (x : ℝ) (bound : |x| ≤ width) :
    coefficientAt D n x = coefficient D n := by
  unfold coefficient coefficientAt
  rw [verticalIntegral_eq_center D holo periodic n x bound]

private theorem coefficientAt_norm_le (D : ℂ → ℂ) (pointwise : PointwiseStripBound D)
    (n : ℤ) (x : ℝ) (bound : |x| ≤ width) :
    ‖coefficientAt D n x‖ ≤ 3000 * Real.exp (-(n : ℝ) * x) := by
  have gBound (y : ℝ) : ‖demodulate D n (point x y)‖ ≤ 3000 * Real.exp (-(n : ℝ) * x) := by
    have inside : point x y ∈ closedStrip := by
      change |(point x y).re| ≤ width
      rwa [point_re]
    unfold demodulate
    rw [norm_mul, Complex.norm_exp]
    have realPart : (-(n : ℂ) * point x y).re = -(n : ℝ) * x := by
      simp [Complex.mul_re, Complex.neg_re, point_re]
    rw [realPart]
    exact mul_le_mul_of_nonneg_right (pointwise _ inside) (Real.exp_pos _).le
  have integralBound : ‖verticalIntegral D n x‖ ≤
      (3000 * Real.exp (-(n : ℝ) * x)) * period := by
    unfold verticalIntegral
    simpa only [sub_zero, abs_of_nonneg period_pos.le] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := period)
        (f := fun y => demodulate D n (point x y)) (fun y _ => gBound y))
  unfold coefficientAt
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg period_pos.le]
  exact (div_le_iff₀ period_pos).mpr integralBound

/-- The exponential decay before the manuscript rounds the base down to 6. -/
theorem coefficient_exp_decay (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (pointwise : PointwiseStripBound D) (n : ℤ) :
    ‖coefficient D n‖ ≤ 3000 * Real.exp (-(n.natAbs : ℝ) * width) := by
  have absCast : |(n : ℝ)| = (n.natAbs : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ℝ)) (Int.abs_eq_natAbs n)
  by_cases nonneg : 0 ≤ n
  · have h : |width| ≤ width := by simp [abs_of_nonneg width_pos.le]
    have decay := coefficientAt_norm_le D pointwise n width h
    rw [coefficientAt_eq_center D holo periodic n width h] at decay
    have ne : (n.natAbs : ℝ) = (n : ℝ) :=
      absCast.symm.trans (abs_of_nonneg (by exact_mod_cast nonneg))
    rwa [ne]
  · have h : |-width| ≤ width := by simp [abs_of_nonneg width_pos.le]
    have decay := coefficientAt_norm_le D pointwise n (-width) h
    rw [coefficientAt_eq_center D holo periodic n (-width) h] at decay
    have ne : (n.natAbs : ℝ) = -(n : ℝ) :=
      absCast.symm.trans (abs_of_nonpos (by exact_mod_cast (le_of_not_ge nonneg)))
    rw [ne, neg_neg]
    simpa only [neg_mul, mul_neg, neg_neg] using decay

/-- The source's useful strict inequality follows from just the first
seven real exponential terms, without numerical complex analysis. -/
theorem six_lt_exp_width : 6 < Real.exp width := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg width_pos.le 7)
  norm_num [width, Finset.sum_range_succ, Nat.factorial_succ]

theorem coefficient_decay (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (pointwise : PointwiseStripBound D) (n : ℤ) :
    ‖coefficient D n‖ ≤ (3000 : ℝ) / 6 ^ n.natAbs := by
  have h := coefficient_exp_decay D holo periodic pointwise n
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, ← div_eq_mul_inv] at h
  exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by norm_num) six_lt_exp_width.le _))

/-- The same coefficient can be integrated on the manuscript's interval
[-π,π]. This only needs periodicity on the central line, not the bound (9). -/
theorem coefficient_eq_centeredIntegral (D : ℂ → ℂ) (periodic : VerticallyPeriodic D) (n : ℤ) :
    coefficient D n =
      (∫ theta in -Real.pi..Real.pi,
        D ((theta : ℂ) * Complex.I) * Complex.exp (-(n : ℂ) * (theta : ℂ) * Complex.I)) /
        (2 * (Real.pi : ℂ)) := by
  have phasePeriodic : Function.Periodic (fun theta : ℝ => demodulate D n (point 0 theta)) period := by
    intro theta
    change demodulate D n (point 0 (theta + period)) = demodulate D n (point 0 theta)
    have shift : point 0 (theta + period) = point 0 theta + (period : ℂ) * Complex.I := by
      unfold point
      push_cast
      ring
    rw [shift]
    apply demodulate_periodic D periodic
    change |(point 0 theta).re| ≤ width
    rw [point_re, abs_zero]
    exact width_pos.le
  have endpoints : -Real.pi + period = Real.pi := by unfold period; ring
  have translated := phasePeriodic.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, endpoints] at translated
  unfold coefficient coefficientAt verticalIntegral
  rw [translated]
  simp only [demodulate, point, Complex.ofReal_zero, zero_add, mul_assoc, period,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-! ## Reconstruct the samples from these same Fourier coefficients -/

private theorem trace_periodic (D : ℂ → ℂ) (periodic : VerticallyPeriodic D) :
    Function.Periodic (fun theta : ℝ => D (point 0 theta)) period := by
  intro theta
  have shift : point 0 (theta + period) = point 0 theta + (period : ℂ) * Complex.I := by
    unfold point
    push_cast
    ring
  change D (point 0 (theta + period)) = D (point 0 theta)
  rw [shift]
  apply periodic
  change |(point 0 theta).re| ≤ width
  rw [point_re, abs_zero]
  exact width_pos.le

private theorem trace_continuous (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip) :
    Continuous (fun theta : ℝ => D (point 0 theta)) := by
  have traceContinuous : Continuous (point 0) := by
    unfold point
    fun_prop
  have maps : MapsTo (point 0) Set.univ closedStrip := by
    intro theta _
    change |(point 0 theta).re| ≤ width
    rw [point_re, abs_zero]
    exact width_pos.le
  exact continuousOn_univ.mp (holo.continuousOn.comp traceContinuous.continuousOn maps)

private def circleTrace (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) : C(AddCircle period, ℂ) where
  toFun := (trace_periodic D periodic).lift
  continuous_toFun := by
    unfold Function.Periodic.lift
    exact (trace_continuous D holo).quotient_lift _

private theorem circleTrace_coe (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (theta : ℝ) :
    circleTrace D holo periodic (theta : AddCircle period) = D (point 0 theta) := rfl

private theorem circle_character (theta : ℝ) (n : ℤ) :
    (@fourier period n) (theta : AddCircle period) =
      Complex.exp ((theta : ℂ) * Complex.I * (n : ℂ)) := by
  rw [fourier_coe_apply]
  unfold period
  push_cast
  congr 1
  have piNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem circleTrace_fourierCoeff (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (n : ℤ) :
    fourierCoeff (circleTrace D holo periodic : AddCircle period → ℂ) n = coefficient D n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have integrands :
      (∫ theta : ℝ in 0..period,
        (@fourier period (-n)) (theta : AddCircle period) • circleTrace D holo periodic
          (theta : AddCircle period)) = verticalIntegral D n 0 := by
    unfold verticalIntegral
    apply intervalIntegral.integral_congr
    intro theta _
    change (@fourier period (-n)) (theta : AddCircle period) •
      circleTrace D holo periodic (theta : AddCircle period) = demodulate D n (point 0 theta)
    rw [circle_character, circleTrace_coe, smul_eq_mul]
    unfold demodulate
    have exponent : Complex.exp ((theta : ℂ) * Complex.I * ((-n : ℤ) : ℂ)) =
        Complex.exp (-(n : ℂ) * point 0 theta) := by
      congr 1
      unfold point
      push_cast
      ring
    rw [exponent, mul_comm]
  rw [integrands]
  simp only [coefficient, coefficientAt, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  simp only [div_eq_mul_inv, mul_one, mul_comm]

private theorem twoSidedGeometric :
    Summable (fun n : ℤ => (3000 : ℝ) / 6 ^ n.natAbs) := by
  have geo : Summable fun n : ℕ => ((6 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have represent (n : ℤ) : (3000 : ℝ) / 6 ^ n.natAbs =
      (3000 : ℝ) * ((6 : ℝ)⁻¹) ^ n.natAbs := by
    rw [div_eq_mul_inv, inv_pow]
  simp only [represent]
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Int.natAbs_natCast] using geo.mul_left (3000 : ℝ)
  · have first := geo.mul_left ((3000 : ℝ) * (6 : ℝ)⁻¹)
    simpa only [Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast,
      pow_succ', mul_assoc] using first

/-- The same contour coefficients give a convergent Fourier expansion on
the central line. No sample-series premise is needed once D is holomorphic
and periodic on the requisite strip and obeys its pointwise cap. -/
theorem center_hasSum (D : ℂ → ℂ) (holo : DifferentiableOn ℂ D closedStrip)
    (periodic : VerticallyPeriodic D) (pointwise : PointwiseStripBound D) (theta : ℝ) :
    HasSum (fun n : ℤ => coefficient D n *
      Complex.exp ((theta : ℂ) * Complex.I * (n : ℂ))) (D (point 0 theta)) := by
  have h : Summable (coefficient D) := Summable.of_norm_bounded twoSidedGeometric
    (coefficient_decay D holo periodic pointwise)
  have hFourier : Summable (fourierCoeff (circleTrace D holo periodic : AddCircle period → ℂ)) :=
    h.congr (fun n => (circleTrace_fourierCoeff D holo periodic n).symm)
  simpa only [circleTrace_fourierCoeff, circleTrace_coe, circle_character, smul_eq_mul] using
    has_pointwise_sum_fourier_series_of_summable hFourier (theta : AddCircle period)


end
end KiwiLean.R400.StripFourier
