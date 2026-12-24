import KiwiLean.R400.LaurentComposition
import KiwiLean.R400.LogFourierStripBridge

/-!
# R400: Laurent reconstruction on the actual regular strip

The existing contour shift identifies each demodulated vertical integral
with the central Fourier coefficient. We reconstruct on every interior
vertical line: its ordinary Fourier coefficients are exactly the central
ones multiplied by the real exponential for that line. Compact circle
traces give the qualitative norm cap, with no extra bound on the
analytic function assumed in this reconstruction.
-/

set_option autoImplicit false

open Complex Set MeasureTheory ENNReal
open scoped Interval Topology

namespace KiwiLean.R400.LaurentCauchy

open StripFourier (period width closedStrip point VerticallyPeriodic coefficient coefficientAt
  demodulate verticalIntegral)

noncomputable section

private theorem period_positive : 0 < period := by unfold period; positivity
private theorem width_positive : 0 < width := by norm_num [width]

local instance : Fact (0 < period) := ⟨period_positive⟩

private theorem point_mem (x θ : ℝ) (inside : |x| ≤ width) : point x θ ∈ closedStrip := by
  simpa [point, closedStrip, Complex.mul_re] using inside

private theorem trace_periodic (F : ℂ → ℂ) (periodic : VerticallyPeriodic F)
    (x : ℝ) (inside : |x| ≤ width) :
    Function.Periodic (fun theta : ℝ => F (point x theta)) period := by
  intro theta
  have shift : point x (theta + period) = point x theta + (period : ℂ) * Complex.I := by
    unfold point
    push_cast
    ring
  change F (point x (theta + period)) = F (point x theta)
  rw [shift]
  exact periodic _ (point_mem x theta inside)

private theorem trace_continuous (F : ℂ → ℂ) (holo : DifferentiableOn ℂ F closedStrip)
    (x : ℝ) (inside : |x| ≤ width) : Continuous (fun theta : ℝ => F (point x theta)) := by
  have ctr : Continuous (point x) := by unfold point; fun_prop
  have maps : MapsTo (point x) Set.univ closedStrip := fun theta _ => point_mem x theta inside
  exact continuousOn_univ.mp (holo.continuousOn.comp ctr.continuousOn maps)

/-- The function on the vertical line as a normalized continuous circle trace. -/
private def verticalTrace (F : ℂ → ℂ) (holo : DifferentiableOn ℂ F closedStrip)
    (periodic : VerticallyPeriodic F) (x : ℝ) (inside : |x| ≤ width) :
    C(AddCircle period, ℂ) where
  toFun := (trace_periodic F periodic x inside).lift
  continuous_toFun := by
    unfold Function.Periodic.lift
    exact (trace_continuous F holo x inside).quotient_lift _

private theorem verticalTrace_coe (F : ℂ → ℂ) (holo : DifferentiableOn ℂ F closedStrip)
    (periodic : VerticallyPeriodic F) (x θ : ℝ) (inside : |x| ≤ width) :
    verticalTrace F holo periodic x inside (θ : AddCircle period) = F (point x θ) := rfl

private theorem fourier_angle (θ : ℝ) (n : ℤ) :
    (@fourier period n) (θ : AddCircle period) =
      Complex.exp ((θ : ℂ) * Complex.I * (n : ℂ)) := by
  rw [fourier_coe_apply]
  unfold period
  push_cast
  congr 1
  have piNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem point_coe_real_add (x θ : ℝ) (n : ℤ) :
    Complex.exp ((n : ℂ) * point x θ) =
      Complex.exp ((n : ℂ) * (x : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I * (n : ℂ)) := by
  unfold point
  rw [mul_add, Complex.exp_add]
  congr 2
  ring

/-- Demodulation absorbs the real coordinate. This is exactly the existing
contour coefficient, not a new absolute-imaginary Fourier convention. -/
private theorem fourierCoeff_verticalTrace (F : ℂ → ℂ)
    (holo : DifferentiableOn ℂ F closedStrip) (periodic : VerticallyPeriodic F)
    (x : ℝ) (inside : |x| ≤ width) (n : ℤ) :
    fourierCoeff (verticalTrace F holo periodic x inside : AddCircle period → ℂ) n =
      Complex.exp ((n : ℂ) * (x : ℂ)) * coefficient F n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
    ← StripFourier.coefficientAt_eq_center F holo periodic n x inside]
  have integrands :
      (∫ theta : ℝ in 0..period,
        (@fourier period (-n)) (theta : AddCircle period) •
          verticalTrace F holo periodic x inside (theta : AddCircle period)) =
      Complex.exp ((n : ℂ) * (x : ℂ)) * verticalIntegral F n x := by
    unfold verticalIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro theta _
    change @fourier period (-n) (theta : AddCircle period) •
      verticalTrace F holo periodic x inside (theta : AddCircle period) =
        Complex.exp ((n : ℂ) * (x : ℂ)) * demodulate F n (point x theta)
    rw [fourier_angle, verticalTrace_coe, smul_eq_mul]
    unfold demodulate
    have shift : Complex.exp (-(n : ℂ) * point x theta) =
        Complex.exp (-((n : ℂ) * (x : ℂ))) *
          Complex.exp ((theta : ℂ) * Complex.I * ((-n : ℤ) : ℂ)) := by
      rw [← Int.cast_neg, point_coe_real_add, Int.cast_neg, neg_mul]
    rw [shift]
    calc
      _ = (Complex.exp ((n : ℂ) * (x : ℂ)) * Complex.exp (-((n : ℂ) * (x : ℂ)))) *
          (Complex.exp ((theta : ℂ) * Complex.I * ((-n : ℤ) : ℂ)) * F (point x theta)) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = _ := by ring
  rw [integrands]
  unfold coefficientAt
  simp [Complex.real_smul, div_eq_mul_inv, mul_left_comm, mul_comm]

private theorem abs_cast (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  simpa only [Int.cast_abs, Int.cast_natCast] using
    congrArg (fun x : ℤ => (x : ℝ)) (Int.abs_eq_natAbs n)

/-- Bound a demodulated normalized integral by the actual sup norm of its
single compact vertical trace. -/
private theorem coefficientAt_bound_trace (F : ℂ → ℂ)
    (holo : DifferentiableOn ℂ F closedStrip) (periodic : VerticallyPeriodic F)
    (x : ℝ) (inside : |x| ≤ width) (n : ℤ) :
    ‖coefficientAt F n x‖ ≤
      ‖verticalTrace F holo periodic x inside‖ * Real.exp (-(n : ℝ) * x) := by
  let M := ‖verticalTrace F holo periodic x inside‖
  let b := M * Real.exp (-(n : ℝ) * x)
  have traceBound (θ : ℝ) : ‖F (point x θ)‖ ≤ M := by
    rw [← verticalTrace_coe F holo periodic x θ inside]
    exact ContinuousMap.norm_coe_le_norm _ _
  have gBound (θ : ℝ) : ‖demodulate F n (point x θ)‖ ≤ b := by
    unfold demodulate b
    rw [norm_mul, Complex.norm_exp]
    have realPart : (-(n : ℂ) * point x θ).re = -(n : ℝ) * x := by
      simp [point, Complex.mul_re]
    rw [realPart]
    exact mul_le_mul_of_nonneg_right (traceBound θ) (Real.exp_pos _).le
  have integralBound : ‖verticalIntegral F n x‖ ≤ b * period := by
    unfold verticalIntegral
    simpa only [sub_zero, abs_of_nonneg period_positive.le] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := period)
        (f := fun y => demodulate F n (point x y)) (fun y _ => gBound y))
  unfold coefficientAt
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg period_positive.le]
  exact (div_le_iff₀ period_positive).mpr integralBound

/-- Every regular periodic function on the actual closed strip has
exponential decay of its exact central coefficients. No imposed
numerical sup bound or extension past this strip is needed here. -/
theorem coefficient_decay_of_regularStrip (F : ℂ → ℂ)
    (holo : DifferentiableOn ℂ F closedStrip) (periodic : VerticallyPeriodic F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ,
      ‖coefficient F n‖ ≤ M * Real.exp (-(n.natAbs : ℝ) * width) := by
  have plus : |width| ≤ width := by rw [abs_of_nonneg width_positive.le]
  have minus : |-width| ≤ width := by rw [abs_neg, abs_of_nonneg width_positive.le]
  let Mplus := ‖verticalTrace F holo periodic width plus‖
  let Mminus := ‖verticalTrace F holo periodic (-width) minus‖
  refine ⟨max Mplus Mminus, (norm_nonneg _).trans (le_max_left Mplus Mminus), ?_⟩
  intro n
  by_cases hn : 0 ≤ n
  · have v := coefficientAt_bound_trace F holo periodic width plus n
    rw [StripFourier.coefficientAt_eq_center F holo periodic n width plus] at v
    have ab : (n.natAbs : ℝ) = (n : ℝ) := (abs_cast n).symm.trans (abs_of_nonneg (by exact_mod_cast hn))
    rw [ab]
    exact v.trans (mul_le_mul_of_nonneg_right (le_max_left Mplus Mminus) (Real.exp_pos _).le)
  · have v := coefficientAt_bound_trace F holo periodic (-width) minus n
    rw [StripFourier.coefficientAt_eq_center F holo periodic n (-width) minus] at v
    have neg : n ≤ 0 := le_of_not_ge hn
    have ab : (n.natAbs : ℝ) = -(n : ℝ) := (abs_cast n).symm.trans (abs_of_nonpos (by exact_mod_cast neg))
    rw [ab, neg_neg]
    have v' : ‖coefficient F n‖ ≤ Mminus * Real.exp ((n : ℝ) * width) := by
      simpa only [neg_mul_neg] using v
    exact v'.trans (mul_le_mul_of_nonneg_right (le_max_right Mplus Mminus) (Real.exp_pos _).le)

private theorem summable_geometric_both {r : ℝ} (nonneg : 0 ≤ r) (small : r < 1) (M : ℝ) :
    Summable (fun n : ℤ => M * r ^ n.natAbs) := by
  have geo : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one nonneg small
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Int.natAbs_natCast] using geo.mul_left M
  · have first := geo.mul_left (M * r)
    simpa only [Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast,
      pow_succ', mul_assoc] using first

private theorem summable_weighted_coefficient (F : ℂ → ℂ)
    (holo : DifferentiableOn ℂ F closedStrip) (periodic : VerticallyPeriodic F)
    (x : ℝ) (inside : |x| < width) :
    Summable (fun n : ℤ => ‖Complex.exp ((n : ℂ) * (x : ℂ)) * coefficient F n‖) := by
  obtain ⟨M, nonneg, cap⟩ := coefficient_decay_of_regularStrip F holo periodic
  let q := Real.exp (-(width - |x|))
  have qsmall : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_geometric_both (Real.exp_pos _).le qsmall M).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  have re : ((n : ℂ) * (x : ℂ)).re = (n : ℝ) * x := by simp [Complex.mul_re]
  rw [re]
  have reLe : (n : ℝ) * x ≤ (n.natAbs : ℝ) * |x| := by
    rw [← abs_cast, ← abs_mul]
    exact le_abs_self _
  calc
    _ ≤ Real.exp ((n.natAbs : ℝ) * |x|) *
        (M * Real.exp (-(n.natAbs : ℝ) * width)) :=
      mul_le_mul (Real.exp_le_exp.mpr reLe) (cap n) (norm_nonneg _) (Real.exp_pos _).le
    _ = M * (Real.exp ((n.natAbs : ℝ) * |x|) *
        Real.exp (-(n.natAbs : ℝ) * width)) := by ring
    _ = M * Real.exp ((n.natAbs : ℝ) * -(width - |x|)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ = M * q ^ n.natAbs := by rw [Real.exp_nat_mul]

/-- The actual central Fourier coefficients form absolutely summable
Laurent data. -/
theorem mass_coefficient_of_regularStrip (F : ℂ → ℂ)
    (holo : DifferentiableOn ℂ F closedStrip) (periodic : VerticallyPeriodic F) :
    mass (coefficient F) ≠ ∞ := by
  apply (mass_ne_top_iff _).mpr
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
    summable_weighted_coefficient F holo periodic 0 (by simpa using width_positive)

/-- Actual two-sided Laurent evaluation on every interior line, not just
the original 24 central samples. -/
theorem hasLaurent_of_regularStrip (F : ℂ → ℂ) (holo : DifferentiableOn ℂ F closedStrip)
    (periodic : VerticallyPeriodic F) (x theta : ℝ) (inside : |x| < width) :
    HasSum (fun n : ℤ => coefficient F n * Complex.exp ((n : ℂ) * point x theta)) (F (point x theta)) := by
  let trace := verticalTrace F holo periodic x inside.le
  have hs : Summable (fourierCoeff (trace : AddCircle period → ℂ)) := by
    exact (summable_weighted_coefficient F holo periodic x inside).of_norm.congr
      (fun n => (fourierCoeff_verticalTrace F holo periodic x inside.le n).symm)
  have sum : HasSum
      (fun n => fourierCoeff (trace : AddCircle period → ℂ) n • @fourier period n (theta : AddCircle period))
      (F (point x theta)) := has_pointwise_sum_fourier_series_of_summable hs (theta : AddCircle period)
  refine sum.congr_fun fun n => ?_
  change _ = fourierCoeff (verticalTrace F holo periodic x inside.le : AddCircle period → ℂ) n •
    @fourier period n (theta : AddCircle period)
  rw [fourierCoeff_verticalTrace F holo periodic x inside.le, fourier_angle, smul_eq_mul,
    point_coe_real_add]
  ring

private theorem closedStrip_subset_logStrip {b : ℝ} (wider : width < b) :
    closedStrip ⊆ logStrip b := fun _ hz => (show _ ≤ width from hz).trans_lt wider

/-- An open-strip analytic periodic function and its actual complex
derivative are both regular on the fixed compact-width strip. -/
theorem function_derivative_regularStrip {b : ℝ} (wider : width < b) (F : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ F (logStrip b))
    (periodic : ∀ z ∈ logStrip b, F (z + (period : ℂ) * Complex.I) = F z) :
    DifferentiableOn ℂ F closedStrip ∧ VerticallyPeriodic F ∧
      DifferentiableOn ℂ (deriv F) closedStrip ∧ VerticallyPeriodic (deriv F) := by
  have sub := closedStrip_subset_logStrip wider
  have dAnalytic : AnalyticOnNhd ℂ (deriv F) (logStrip b) :=
    fun z hz => (analytic z hz).deriv
  refine ⟨analytic.differentiableOn.mono sub, fun z hz => periodic z (sub hz),
    dAnalytic.differentiableOn.mono sub, ?_⟩
  intro z hz
  let step : ℂ := (period : ℂ) * Complex.I
  have hOpen : IsOpen (logStrip b) := isOpen_lt Complex.continuous_re.abs continuous_const
  have nz := sub hz
  have moved : z + step ∈ logStrip b := by
    simpa [step, logStrip, Complex.add_re, Complex.mul_re] using nz
  have hd : HasDerivAt F (deriv F (z + step)) (z + step) :=
    (analytic _ moved).differentiableAt.hasDerivAt
  have nearby : F =ᶠ[𝓝 z] fun u => F (u + step) := by
    filter_upwards [hOpen.mem_nhds nz] with u hu
    exact (periodic u hu).symm
  exact ((hd.comp_add_const z step).congr_of_eventuallyEq nearby).deriv.symm

/-- For the actual complex derivative the central Laurent coefficient is
n times the original coefficient, including the constant mode. -/
theorem coefficient_deriv_of_periodicAnalytic {b : ℝ} (positive : 0 < b) (F : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ F (logStrip b))
    (periodic : ∀ z ∈ logStrip b, F (z + (period : ℂ) * Complex.I) = F z) (n : ℤ) :
    coefficient (deriv F) n = (n : ℂ) * coefficient F n := by
  have axisComplex (theta : ℝ) : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (theta : ℂ) := by
    simpa using (hasDerivAt_id (theta : ℂ)).mul_const Complex.I
  have axisReal (theta : ℝ) : HasDerivAt logAxis Complex.I theta := (axisComplex theta).comp_ofReal
  have axisCont : Continuous logAxis := continuous_iff_continuousAt.2 fun theta =>
    (axisReal theta).continuousAt
  have inside (theta : ℝ) : logAxis theta ∈ logStrip b := by
    simpa [logStrip, logAxis, Complex.mul_re] using positive
  rw [← logFourierCoeff_eq_stripCoefficient, ← logFourierCoeff_eq_stripCoefficient]
  apply logFourierCoeff_closed_trace_derivative
  · change F (logAxis period) = F (logAxis 0)
    have per := periodic (logAxis 0) (inside 0)
    simpa [logAxis] using per
  · intro theta _
    have hasD := (analytic _ (inside theta)).differentiableAt.hasDerivAt
    have along : HasDerivAt (F ∘ logAxis) (deriv F (logAxis theta) * Complex.I) theta :=
      (hasD.comp (theta : ℂ) (axisComplex theta)).comp_ofReal
    simpa only [mul_comm, Function.comp_apply] using along
  · exact (continuous_iff_continuousAt.2 fun theta =>
      ((analytic _ (inside theta)).deriv.continuousAt).comp (axisCont.continuousAt (x := theta))).continuousOn

private theorem fourier_zeroLine (theta : ℝ) (n : ℤ) :
    @fourier period n (theta : AddCircle period) = Complex.exp ((n : ℂ) * point 0 theta) := by
  rw [fourier_angle, point_coe_real_add]
  simp

/-- Supply the two actual central expansions and both absolute masses
required by the analytic composition, from regularity of p itself. -/
theorem liftPerturbation_expansions {b : ℝ} (wider : width < b) (p : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ p (logStrip b))
    (periodic : ∀ z ∈ logStrip b, p (z + (period : ℂ) * Complex.I) = p z) :
    mass (coefficient p) ≠ ∞ ∧
      mass (fun n : ℤ => (n : ℂ) * coefficient p n) ≠ ∞ ∧
      (∀ theta : ℝ, value (coefficient p) (theta : AddCircle period) = p (point 0 theta)) ∧
      (∀ theta : ℝ, value (fun n : ℤ => (n : ℂ) * coefficient p n)
        (theta : AddCircle period) = deriv p (point 0 theta)) := by
  obtain ⟨pHolo, pPer, dHolo, dPer⟩ := function_derivative_regularStrip wider p analytic periodic
  have dCoef : coefficient (deriv p) = fun n : ℤ => (n : ℂ) * coefficient p n :=
    funext (coefficient_deriv_of_periodicAnalytic (width_positive.trans wider) p analytic periodic)
  refine ⟨mass_coefficient_of_regularStrip p pHolo pPer, ?_, ?_, ?_⟩
  · rw [← dCoef]
    exact mass_coefficient_of_regularStrip (deriv p) dHolo dPer
  · intro theta
    change (∑' n : ℤ, coefficient p n * @fourier period n (theta : AddCircle period)) = _
    simp_rw [fourier_zeroLine]
    exact (hasLaurent_of_regularStrip p pHolo pPer 0 theta (by simpa using width_positive)).tsum_eq
  · intro theta
    rw [← dCoef]
    change (∑' n : ℤ, coefficient (deriv p) n * @fourier period n (theta : AddCircle period)) = _
    simp_rw [fourier_zeroLine]
    exact (hasLaurent_of_regularStrip (deriv p) dHolo dPer 0 theta (by simpa using width_positive)).tsum_eq

/-- The exact paired positive/negative expansion at any interior point.
The zero coefficient is the independent additive constant in the
composed logarithm, not a term in its weighted harmonic sum. -/
theorem hasLaurent_pairs_of_regularStrip (F : ℂ → ℂ)
    (holo : DifferentiableOn ℂ F closedStrip) (periodic : VerticallyPeriodic F)
    (v : ℂ) (inside : |v.re| < width) :
    HasSum (fun i : ℕ =>
      coefficient F (harmonicIndex (i + 1) false) *
        Complex.exp ((harmonicIndex (i + 1) false : ℂ) * v) +
      coefficient F (harmonicIndex (i + 1) true) *
        Complex.exp ((harmonicIndex (i + 1) true : ℂ) * v))
      (F v - coefficient F 0) := by
  let f (n : ℤ) := coefficient F n * Complex.exp ((n : ℂ) * v)
  have hsum : HasSum f (F v) := by
    have sums := hasLaurent_of_regularStrip F holo periodic v.re v.im inside
    rw [show point v.re v.im = v from Complex.re_add_im v] at sums
    exact sums
  have pos : Summable (fun n : ℕ => f (n : ℤ)) :=
    hsum.summable.comp_injective (i := fun n : ℕ => (n : ℤ)) Int.ofNat_injective
  have neg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hsum.summable.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (by
      intro a b eq
      change -((a : ℤ) + 1) = -((b : ℤ) + 1) at eq
      omega)
  have posTail : Summable (fun n : ℕ => f ((n : ℤ) + 1)) := by
    have tail := pos.comp_injective (i := fun n : ℕ => n + 1) (by
      intro a b eq
      change a + 1 = b + 1 at eq
      omega)
    change Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) at tail
    simpa only [Nat.cast_add, Nat.cast_one] using tail
  have posSplit : (∑' n : ℕ, f (n : ℤ)) = f 0 + ∑' n : ℕ, f ((n : ℤ) + 1) := by
    simpa only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
      (pos.sum_add_tsum_nat_add 1).symm
  have pairEq : (∑' n : ℕ, f ((n : ℤ) + 1)) + (∑' n : ℕ, f (-((n : ℤ) + 1))) =
      F v - coefficient F 0 := by
    have eq := hsum.tsum_eq
    rw [tsum_of_nat_of_neg_add_one pos neg, posSplit] at eq
    have fzero : f 0 = coefficient F 0 := by simp [f]
    rw [fzero] at eq
    linear_combination eq
  have paired := posTail.hasSum.add neg.hasSum
  rw [pairEq] at paired
  simpa [f, harmonicIndex, Nat.cast_add] using paired


set_option maxRecDepth 2048 in
/-- The source half-width log(39)/2 really contains the fixed checked
closed strip. This does not use a guessed decimal value of log(39). -/
theorem sourceWidth_gt_checkedWidth : width < Real.log 39 / 2 := by
  have tail : Real.exp ((18 / 5 : ℚ) : ℝ) ≤ (expUpperRational (18 / 5) : ℝ) :=
    expUpperRational_sound (by norm_num)
  have bound : expUpperRational (18 / 5) < (39 : ℚ) := by
    unfold expUpperRational
    decide +kernel
  have lifted : (expUpperRational (18 / 5) : ℝ) < 39 := by exact_mod_cast bound
  have expLT : Real.exp (18 / 5 : ℝ) < 39 := by
    have exactAlpha : ((18 / 5 : ℚ) : ℝ) = (18 / 5 : ℝ) := by norm_num
    rw [exactAlpha] at tail
    exact tail.trans_lt lifted
  have logLT : (18 / 5 : ℝ) < Real.log 39 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr expLT
  norm_num [width]
  linarith

/-- Same actual per-cell readout, now deriving both p/p′ expansions and
the H expansion from ordinary analytic periodic strip input. There is
no supplied Fourier representation at the composed points. -/
theorem replayMajorantCell_sound_of_periodicAnalytic
    (t k : ℕ) (result : ℚ × ℚ) (accepted : replayMajorantCell t k = .ok result)
    (offset : ℂ) (p H : ℂ → ℂ) (A : ℤ → ℝ≥0∞) (Hcap : ℕ → Bool → ℝ≥0∞)
    (zero : A 0 = 0)
    (near : ∀ i < 16, ∀ s, A (harmonicIndex (i + 1) s) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s))
    (far : ∀ i : ℕ, ∀ s, A (harmonicIndex (i + 17) s) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    (nearTable : ∀ i < 10, ∀ s,
      Hcap (i + 1) s ≤ (coefficientMillionths t s (i + 1) : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞))
    (farTable : ∀ n ≥ 11, ∀ s, Hcap n s ≤
      ENNReal.ofReal ((3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n))
    (lo : (shiftLower k : ℝ) / 1000 ≤ offset.re)
    (hi : offset.re ≤ (shiftUpper k : ℝ) / 1000)
    {pWidth hWidth : ℝ} (pWider : width < pWidth) (hWider : width < hWidth)
    (pAnalytic : AnalyticOnNhd ℂ p (logStrip pWidth))
    (hAnalytic : AnalyticOnNhd ℂ H (logStrip hWidth))
    (pPeriodic : ∀ z ∈ logStrip pWidth, p (z + (period : ℂ) * Complex.I) = p z)
    (hPeriodic : ∀ z ∈ logStrip hWidth, H (z + (period : ℂ) * Complex.I) = H z)
    (aBound : ∀ n, ‖coefficient p n‖ₑ ≤ A n)
    (weight : ∀ j : ℕ, 0 < j → ∀ s : Bool, ‖coefficient H (harmonicIndex j s)‖ₑ ≤ Hcap j s)
    (smallDerivative : ∀ theta : ℝ, ‖deriv p (point 0 theta)‖ < 1)
    (shiftInterior : ∀ theta : ℝ, |(shiftedLift offset p (point 0 theta)).re| < width)
    {rho : ℝ≥0∞} (radius : rho ≤ boundRat majorantRatio) :
    let gamma (n : ℕ) := ‖coefficient (composedPeriodicLog offset p H (-(t : ℤ))) n‖ₑ
    rho * gamma 1 ≤ boundRat result.1 ∧
      (∑' i : ℕ, rho ^ (i + 2) * gamma (i + 2)) ≤ boundRat result.2 := by
  obtain ⟨absP, absDP, pExpansion, derivativeExpansion⟩ :=
    liftPerturbation_expansions pWider p pAnalytic pPeriodic
  have hHolo : DifferentiableOn ℂ H closedStrip :=
    hAnalytic.differentiableOn.mono (closedStrip_subset_logStrip hWider)
  have hPer : VerticallyPeriodic H := fun z hz => hPeriodic z (closedStrip_subset_logStrip hWider hz)
  exact replayMajorantCell_sound_of_laurent t k result accepted offset p H (coefficient H)
    A Hcap zero near far nearTable farTable lo hi absP absDP aBound weight pExpansion
    derivativeExpansion smallDerivative
    (fun theta => hasLaurent_pairs_of_regularStrip H hHolo hPer _ (shiftInterior theta)) radius


end
end KiwiLean.R400.LaurentCauchy
