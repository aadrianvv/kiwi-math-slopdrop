module

public import KiwiLean.R400.ThetaDeck
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# R400 §2: the exact deck shift on the Möbius strip chart

For the right-half-plane exponential coordinate u, the two fixed
points of A³B are 3 ± sqrt 6. Their cross ratio on the chart is i/u.
Multiplication of u by exp(2 ell) gives exactly the positive deck
action; multiplication by its inverse gives the inverse action.
Consequently G, A and D are genuinely 2πi-periodic for theta lambda.
The statement does not assert path lifting or full uniformization.
-/

namespace KiwiLean.R400.StripDeckPeriod

open ThetaDeck JacobiProduct ThetaLambdaLaw ModularLogDerivative
open IntervalReplay SampleD StripGeometry StripFourier Set Filter
open scoped Topology
noncomputable section

def sourceWidth (ell : ℝ) : ℝ := Real.pi ^ 2 / (2 * ell)
def sourceStrip (ell : ℝ) : Set ℂ := {v | |v.re| < sourceWidth ell}
def verticalStep : ℂ := (period : ℂ) * Complex.I

theorem ell_pos {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) : 0 < ell :=
  lt_of_le_of_ne nonneg (by intro eq; rw [← eq, Real.cosh_zero] at value; norm_num at value)

theorem isOpen_sourceStrip (ell : ℝ) : IsOpen (sourceStrip ell) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

theorem sourceStrip_vertical {ell : ℝ} {v : ℂ} (hv : v ∈ sourceStrip ell) :
    v + verticalStep ∈ sourceStrip ell := by
  change |(v + verticalStep).re| < sourceWidth ell
  change |v.re| < sourceWidth ell at hv
  simpa [verticalStep, Complex.add_re, Complex.mul_re] using hv

private theorem angle_abs (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (v : ℂ) :
    |(exactAlpha t ell * v).im| = ell / Real.pi * |v.re| := by
  have unit : |((caseSign t : ℤ) : ℝ)| = 1 := by by_cases first : t = 1 <;> simp [caseSign, first]
  have scalar : |((caseSign t : ℤ) : ℝ) * ell / Real.pi| = ell / Real.pi := by
    rw [abs_div, abs_mul, unit, one_mul, abs_of_nonneg nonneg, abs_of_nonneg Real.pi_pos.le]
  simp [exactAlpha, Complex.mul_re, Complex.mul_im, abs_mul, scalar]

private theorem chart_cos_pos (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    {v : ℂ} (hv : v ∈ sourceStrip ell) :
    0 < Real.cos (exactAlpha t ell * v).im := by
  have positive := ell_pos nonneg value
  have fac := div_pos positive Real.pi_pos
  change |v.re| < sourceWidth ell at hv
  have half : (ell / Real.pi) * sourceWidth ell = Real.pi / 2 := by
    unfold sourceWidth
    field_simp [positive.ne', Real.pi_ne_zero]
  apply Real.cos_pos_of_mem_Ioo
  apply abs_lt.mp
  rw [angle_abs t nonneg, ← half]
  exact mul_lt_mul_of_pos_left hv fac

theorem tauCurve_upper (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    {v : ℂ} (hv : v ∈ sourceStrip ell) : tauCurve (exactAlpha t ell) v ∈ upper := by
  let w := exactAlpha t ell * v
  have c : 0 < Real.cos w.im := chart_cos_pos t nonneg value hv
  have sinlt : Real.sin w.im < 1 := by
    apply lt_of_le_of_ne (Real.sin_le_one _)
    intro h
    have q := Real.cos_sq_add_sin_sq w.im
    rw [h] at q
    nlinarith
  have denom : 0 < Real.cosh w.re - Real.sin w.im :=
    sub_pos.mpr (sinlt.trans_le (Real.one_le_cosh _))
  change 0 < (exactTau (Complex.exp w)).im
  rw [tau_im_of_exp w denom]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) c) denom

theorem closedStrip_subset_sourceStrip {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    closedStrip ⊆ sourceStrip ell := by
  intro v hv
  have bound : width < sourceWidth ell := by
    unfold width sourceWidth
    apply (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (ell_pos nonneg value))).2
    have lp := length_lt nonneg value
    have pp : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2
    linarith
  exact (show |v.re| ≤ width from hv).trans_lt bound

def fixedPlus : ℂ := 3 + Real.sqrt 6
def fixedMinus : ℂ := 3 - Real.sqrt 6
def fixedRatio (z : ℂ) : ℂ := (z - fixedPlus) / (z - fixedMinus)

private theorem root_sq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem root_nz : (Real.sqrt 6 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'

private theorem fixedMinus_ne {z : ℂ} (hz : z ∈ upper) : z - fixedMinus ≠ 0 := by
  have positive : 0 < z.im := hz
  intro h
  have zz : z = fixedMinus := sub_eq_zero.mp h
  rw [zz] at positive
  simp [fixedMinus] at positive

private theorem twoZ_ne {z : ℂ} (hz : z ∈ upper) : 2 * z - 1 ≠ 0 := by
  have positive : 0 < z.im := hz
  intro h
  have imag := congrArg Complex.im h
  simp [Complex.mul_im] at imag
  linarith

theorem fixedRatio_injective_on_upper : Set.InjOn fixedRatio upper := by
  intro x hx y hy hr
  have eq := (div_eq_div_iff (fixedMinus_ne hx) (fixedMinus_ne hy)).mp hr
  have factored : (fixedPlus - fixedMinus) * (x - y) = 0 := by
    linear_combination eq
  have distinct : fixedPlus - fixedMinus ≠ 0 := by
    have eqm : fixedPlus - fixedMinus = 2 * (Real.sqrt 6 : ℂ) := by
      unfold fixedPlus fixedMinus
      ring
    rw [eqm]
    exact mul_ne_zero (by norm_num) root_nz
  exact sub_eq_zero.mp ((mul_eq_zero.mp factored).resolve_left distinct)

theorem tau_denominator_ne {u : ℂ} (h : exactTau u ∈ upper) : u - Complex.I ≠ 0 := by
  have hpos : 0 < (exactTau u).im := h
  intro z
  have hu := sub_eq_zero.mp z
  rw [hu] at hpos
  simp [exactTau] at hpos

theorem fixedRatio_chart {u : ℂ} (hdom : u - Complex.I ≠ 0) :
    fixedRatio (exactTau u) = Complex.I / u := by
  have left :
      exactTau u - fixedPlus = (2 * (Real.sqrt 6 : ℂ) * Complex.I) / (u - Complex.I) := by
    unfold exactTau fixedPlus
    field_simp [hdom]
    ring
  have right :
      exactTau u - fixedMinus = (2 * (Real.sqrt 6 : ℂ) * u) / (u - Complex.I) := by
    unfold exactTau fixedMinus
    field_simp [hdom]
    ring
  rw [fixedRatio, left, right, div_div_div_cancel_right₀ hdom,
    mul_div_mul_left _ _ (mul_ne_zero (by norm_num) root_nz)]

private theorem fixedRatio_W {z : ℂ} (hz : z ∈ upper) :
    fixedRatio (W z) =
      ((5 - 2 * (Real.sqrt 6 : ℂ)) / (5 + 2 * (Real.sqrt 6 : ℂ))) * fixedRatio z := by
  have denom := twoZ_ne hz
  have nplus : (11 * z - 6) - fixedPlus * (2 * z - 1) =
      (5 - 2 * (Real.sqrt 6 : ℂ)) * (z - fixedPlus) := by
    unfold fixedPlus
    linear_combination -2 * root_sq
  have nminus : (11 * z - 6) - fixedMinus * (2 * z - 1) =
      (5 + 2 * (Real.sqrt 6 : ℂ)) * (z - fixedMinus) := by
    unfold fixedMinus
    linear_combination -2 * root_sq
  have Wplus : W z - fixedPlus = ((11 * z - 6) - fixedPlus * (2 * z - 1)) / (2 * z - 1) := by
    rw [W_apply hz]
    apply (eq_div_iff denom).mpr
    rw [sub_mul, div_mul_cancel₀ _ denom]
  have Wminus : W z - fixedMinus = ((11 * z - 6) - fixedMinus * (2 * z - 1)) / (2 * z - 1) := by
    rw [W_apply hz]
    apply (eq_div_iff denom).mpr
    rw [sub_mul, div_mul_cancel₀ _ denom]
  rw [fixedRatio, Wplus, Wminus, div_div_div_cancel_right₀ denom, nplus, nminus, mul_div_mul_comm,
    fixedRatio]

def dilation (ell : ℝ) : ℂ := Complex.exp (2 * (ell : ℂ))

theorem dilation_ne_zero (ell : ℝ) : dilation ell ≠ 0 := Complex.exp_ne_zero _

private theorem multiplier {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    (5 - 2 * (Real.sqrt 6 : ℂ)) / (5 + 2 * (Real.sqrt 6 : ℂ)) = (dilation ell)⁻¹ := by
  have hs : Real.sinh ell = 2 * Real.sqrt 6 := by
    apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr nonneg) (by positivity)).mp
    have eq := Real.cosh_sq_sub_sinh_sq ell
    rw [value] at eq
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  have addE : (5 : ℂ) + 2 * (Real.sqrt 6 : ℂ) = Complex.exp (ell : ℂ) := by
    rw [← Complex.ofReal_exp]
    exact_mod_cast (by rw [← value, ← hs, Real.cosh_add_sinh] :
      (5 : ℝ) + 2 * Real.sqrt 6 = Real.exp ell)
  have subE : (5 : ℂ) - 2 * (Real.sqrt 6 : ℂ) = Complex.exp (-(ell : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact_mod_cast (by rw [← value, ← hs, Real.cosh_sub_sinh] :
      (5 : ℝ) - 2 * Real.sqrt 6 = Real.exp (-ell))
  rw [addE, subE, ← Complex.exp_sub, dilation, ← Complex.exp_neg]
  congr 1
  ring

/-- The actual positive trace-ten action sends u to exp(2 ell) u. -/
theorem tau_chart_positive_deck {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) {u : ℂ}
    (un : u ≠ 0) (inside : exactTau u ∈ upper)
    (insideScaled : exactTau (dilation ell * u) ∈ upper) :
    exactTau (dilation ell * u) = W (exactTau u) := by
  apply fixedRatio_injective_on_upper insideScaled (W_upper inside)
  rw [fixedRatio_chart (tau_denominator_ne insideScaled), fixedRatio_W inside,
    fixedRatio_chart (tau_denominator_ne inside), multiplier nonneg value]
  field_simp [dilation_ne_zero ell, un]

private theorem alpha_vertical (t : ℕ) (ell : ℝ) :
    exactAlpha t ell * verticalStep = ((2 * ((caseSign t : ℤ) : ℝ) * ell : ℝ) : ℂ) := by
  have pNZ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold exactAlpha verticalStep period
  push_cast
  field_simp [pNZ]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem exp_vertical_first (ell : ℝ) {t : ℕ} (first : t = 1) (v : ℂ) :
    Complex.exp (exactAlpha t ell * (v + verticalStep)) = dilation ell * Complex.exp (exactAlpha t ell * v) := by
  rw [mul_add, Complex.exp_add, alpha_vertical]
  simp [caseSign, first, dilation, mul_comm]

theorem exp_vertical_second (ell : ℝ) {t : ℕ} (second : t ≠ 1) (v : ℂ) :
    Complex.exp (exactAlpha t ell * (v + verticalStep)) =
      (dilation ell)⁻¹ * Complex.exp (exactAlpha t ell * v) := by
  rw [mul_add, Complex.exp_add, alpha_vertical, dilation, ← Complex.exp_neg]
  have eq : ((2 * ((caseSign t : ℤ) : ℝ) * ell : ℝ) : ℂ) = -(2 * (ell : ℂ)) := by
    simp [caseSign, second]
  rw [eq, mul_comm]

/-- Original section 2 deck action for both signs, on the full open
strip (not merely its narrow numerical rectangle). -/
theorem tauCurve_vertical (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    {v : ℂ} (hv : v ∈ sourceStrip ell) :
    tauCurve (exactAlpha t ell) (v + verticalStep) =
      if t = 1 then W (tauCurve (exactAlpha t ell) v) else Winv (tauCurve (exactAlpha t ell) v) := by
  have in₀ := tauCurve_upper t nonneg value hv
  have in₁ := tauCurve_upper t nonneg value (sourceStrip_vertical hv)
  by_cases first : t = 1
  · rw [ite_eq_left first]
    unfold tauCurve at *
    rw [exp_vertical_first ell first] at in₁ ⊢
    exact tau_chart_positive_deck nonneg value (Complex.exp_ne_zero _) in₀ in₁
  · rw [ite_eq_right first]
    unfold tauCurve at *
    let u := Complex.exp (exactAlpha t ell * (v + verticalStep))
    have hu : dilation ell * u = Complex.exp (exactAlpha t ell * v) := by
      unfold u
      rw [exp_vertical_second ell first]
      exact mul_inv_cancel_left₀ (dilation_ne_zero ell) _
    have shifted := tau_chart_positive_deck nonneg value (Complex.exp_ne_zero _) in₁
      (show exactTau (dilation ell * u) ∈ upper by rw [hu]; exact in₀)
    rw [hu] at shifted
    rw [shifted, Winv_W]

/-- The actual lifted target templates of (2) are periodic, without a
covering assumption. At this stage no particular f has been lifted. -/
theorem modularG_vertical (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    {v : ℂ} (hv : v ∈ sourceStrip ell) :
    modularG t thetaLambda (exactAlpha t ell) (v + verticalStep) =
      modularG t thetaLambda (exactAlpha t ell) v := by
  have hi := tauCurve_upper t nonneg value hv
  unfold modularG
  rw [tauCurve_vertical t nonneg value hv]
  by_cases first : t = 1
  · simp only [ite_eq_left first, lambda_W hi]
  · simp only [ite_eq_right first, lambda_Winv hi]

/-- Differentiate the periodicity on a whole neighborhood before using
it at an individual v. -/
theorem sourceA_vertical (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    {v : ℂ} (hv : v ∈ sourceStrip ell) :
    sourceA t thetaLambda (exactAlpha t ell) (v + verticalStep) =
      sourceA t thetaLambda (exactAlpha t ell) v := by
  have nearby : (fun w => modularG t thetaLambda (exactAlpha t ell) (w + verticalStep)) =ᶠ[𝓝 v]
      modularG t thetaLambda (exactAlpha t ell) := by
    filter_upwards [(isOpen_sourceStrip ell).mem_nhds hv] with w hw
    exact modularG_vertical t nonneg value hw
  have derivatives :
      deriv (modularG t thetaLambda (exactAlpha t ell)) (v + verticalStep) =
        deriv (modularG t thetaLambda (exactAlpha t ell)) v := by
    simpa only [deriv_comp_add_const] using nearby.deriv_eq
  unfold sourceA
  rw [derivatives, modularG_vertical t nonneg value hv]

theorem sourceD_periodic (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    StripFourier.VerticallyPeriodic (sourceD t thetaLambda ell) := by
  intro v hv
  have openMem := closedStrip_subset_sourceStrip nonneg value hv
  have nearby : (fun w => sourceA t thetaLambda (exactAlpha t ell) (w + verticalStep)) =ᶠ[𝓝 v]
      sourceA t thetaLambda (exactAlpha t ell) := by
    filter_upwards [(isOpen_sourceStrip ell).mem_nhds openMem] with w hw
    exact sourceA_vertical t nonneg value hw
  have derivatives :
      deriv (sourceA t thetaLambda (exactAlpha t ell)) (v + verticalStep) =
        deriv (sourceA t thetaLambda (exactAlpha t ell)) v := by
    simpa only [deriv_comp_add_const] using nearby.deriv_eq
  change logDeriv (sourceA t thetaLambda (exactAlpha t ell)) (v + verticalStep) = _
  rw [sourceD, logDeriv_apply, logDeriv_apply, derivatives, sourceA_vertical t nonneg value openMem]

/-- No periodicity assumption is needed for the exact theta-derived
D's pointwise estimate. This is separate from the specific f lift. -/
theorem sourceD_bound_unconditional_period (t : ℕ) {ell : ℝ}
    (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    PointwiseStripBound (sourceD t thetaLambda ell) :=
  sourceD_pointwiseStrip t thetaLambda thetaLambdaData nonneg value (sourceD_periodic t nonneg value)

end
end KiwiLean.R400.StripDeckPeriod
