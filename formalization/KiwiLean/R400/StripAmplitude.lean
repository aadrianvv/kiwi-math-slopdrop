module

public import KiwiLean.R400.JacobiProductBound
public import KiwiLean.R400.FourierSampleD
public import KiwiLean.R400.FourierStripHandoff
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# R400 §5: the source's 3000 pointwise bound from its geometric inputs

This proves the numerical use of Y, R, and the two tau derivative
bounds in PROOF.md:166–178. The four geometric bounds and the displayed
formula for D remain explicit; no Fourier expansion or decay is assumed.
-/

namespace KiwiLean.R400.StripAmplitude

open JacobiProduct IntervalReplay SampleD
noncomputable section

private theorem quadratic_exp_lower {x : ℝ} (nonneg : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg nonneg 3
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The original R < 0.74 follows from the geometric lower bound Y > 0.10. -/
theorem radius_lt_of_height {z : ℂ} (low : 1 / 10 < z.im) : radius z < 37 / 50 := by
  have hy : 0 < z.im := by linarith
  have hpi : 31 / 10 < Real.pi := by linarith [Real.pi_gt_d2]
  have hx : 31 / 100 < Real.pi * z.im := by
    calc
      _ = (31 / 10 : ℝ) * (1 / 10) := by norm_num
      _ < Real.pi * (1 / 10) := mul_lt_mul_of_pos_right hpi (by norm_num)
      _ ≤ Real.pi * z.im := mul_le_mul_of_nonneg_left low.le Real.pi_pos.le
  have hq := quadratic_exp_lower (mul_nonneg Real.pi_pos.le hy.le)
  have hsq : (31 / 100 : ℝ) ^ 2 ≤ (Real.pi * z.im) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hx.le 2
  have hlarge : (50 / 37 : ℝ) < Real.exp (Real.pi * z.im) := by nlinarith
  rw [radius, neg_mul, Real.exp_neg]
  have hi := (inv_lt_inv₀ (Real.exp_pos (Real.pi * z.im))
    (show (0 : ℝ) < 50 / 37 by norm_num)).mpr hlarge
  norm_num at hi ⊢
  exact hi

/-- A stronger elementary bound is YR ≤ 1/6; it implies the source's
YR ≤ 0.32. This avoids an optimization of x exp(-x). -/
theorem height_mul_radius_le {z : ℂ} (positive : 0 ≤ z.im) :
    z.im * radius z ≤ 8 / 25 := by
  have hx : 0 ≤ Real.pi * z.im := mul_nonneg Real.pi_pos.le positive
  have twoX : 2 * (Real.pi * z.im) ≤ Real.exp (Real.pi * z.im) := by
    nlinarith [quadratic_exp_lower hx, sq_nonneg (Real.pi * z.im - 1)]
  have sixY : 6 * z.im ≤ Real.exp (Real.pi * z.im) :=
    (by nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) positive] :
      6 * z.im ≤ 2 * (Real.pi * z.im)).trans twoX
  rw [radius, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.exp_pos (Real.pi * z.im)])

/-- Final scalar estimate in the first half of (9). The four geometric
inputs are exactly the bounds in lines 169–170, with strict upper
bounds relaxed to non-strict ones. The last input is the Jacobi estimate. -/
theorem norm_combination_le {z slope rate A : ℂ}
    (low : 1 / 10 < z.im) (high : z.im ≤ 20)
    (speed : ‖slope‖ ≤ 3 * z.im) (rateBound : ‖rate‖ ≤ 7)
    (thetaBound : ‖A‖ ≤ Real.pi * (1 / 4 + 3 * radius z / (1 - radius z) ^ 3)) :
    ‖rate + 4 * slope * A‖ ≤ 3000 := by
  have hy : 0 ≤ z.im := by linarith
  have hr := radius_lt_of_height low
  have hm := height_mul_radius_le hy
  have hden : (13 / 50 : ℝ) ≤ 1 - radius z := by linarith
  have hratio : 3 * (z.im * radius z) / (1 - radius z) ^ 3 ≤
      (3 * (8 / 25)) / (13 / 50) ^ 3 := by
    have hn : 0 ≤ 3 * (z.im * radius z) :=
      mul_nonneg (by norm_num) (mul_nonneg hy (radius_pos z).le)
    calc
      _ ≤ 3 * (z.im * radius z) / (13 / 50) ^ 3 :=
        div_le_div_of_nonneg_left hn (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 3)
      _ ≤ _ := by gcongr
  have hquarter : z.im / 4 ≤ 5 := by linarith
  have hscale : z.im / 4 + 3 * (z.im * radius z) / (1 - radius z) ^ 3 ≤
      5 + 3 * (8 / 25) / (13 / 50) ^ 3 := add_le_add hquarter hratio
  have hconst : 0 ≤ (5 : ℝ) + 3 * (8 / 25) / (13 / 50) ^ 3 := by norm_num
  have hpi : Real.pi ≤ 22 / 7 := by linarith [Real.pi_lt_d4]
  calc
    _ ≤ ‖rate‖ + 4 * ‖slope‖ * ‖A‖ := by
      simpa using norm_add_le rate (4 * slope * A)
    _ ≤ 7 + 4 * (3 * z.im) * (Real.pi * (1 / 4 + 3 * radius z / (1 - radius z) ^ 3)) := by
      gcongr
    _ = 7 + 12 * Real.pi * (z.im / 4 + 3 * (z.im * radius z) / (1 - radius z) ^ 3) := by ring
    _ ≤ 7 + 12 * Real.pi * (5 + 3 * (8 / 25) / (13 / 50) ^ 3) := by gcongr
    _ ≤ 7 + 12 * (22 / 7) * (5 + 3 * (8 / 25) / (13 / 50) ^ 3) := by gcongr
    _ ≤ _ := by norm_num

/-- Line 178 directly for a given analytic theta function and the formula
D = tau''/tau' + 4 tau' (theta'/theta)(tau). -/
theorem norm_on_of_thetaProduct (domain : Set ℂ)
    (t : ℕ) (D tau slope rate theta : ℂ → ℂ)
    (jacobi : Set.EqOn theta (thetaProduct t) upper)
    (agrees : ∀ v ∈ domain, D v = rate v + 4 * slope v * logDeriv theta (tau v))
    (geometry : ∀ v ∈ domain,
      1 / 10 < (tau v).im ∧ (tau v).im ≤ 20 ∧ ‖slope v‖ ≤ 3 * (tau v).im ∧ ‖rate v‖ ≤ 7) :
    ∀ v ∈ domain, ‖D v‖ ≤ 3000 := by
  intro v hv
  obtain ⟨low, high, speed, acceleration⟩ := geometry v hv
  have hupper : tau v ∈ upper := by
    change 0 < (tau v).im
    linarith
  rw [agrees v hv]
  exact norm_combination_le low high speed acceleration
    (theta_logDeriv_bound_of_identification t theta jacobi hupper)

/-! ## Identify the quotient differentiated by the sample evaluator -/

/-- The actual theta series used by the executable, including the
quarter-power prefactor in the second case. -/
def thetaSeries (t : ℕ) (z : ℂ) : ℂ :=
  thetaPrefactor t z * powerSeries (thetaCoefficient t) (exactNome z)

/-- The classical identities not supplied by pinned Mathlib: the exact
original theta series, not a new analytic function, equals its product. -/
def JacobiSeriesIdentity (t : ℕ) : Prop := Set.EqOn (thetaSeries t) (thetaProduct t) upper

private theorem mode_hasDerivAt (t n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => modeTerm (thetaCoefficient t) (exactNome w) n)
      ((Complex.I * (Real.pi : ℂ)) * modeTerm (weightedCoefficient t) (exactNome z) n) z := by
  let a : ℂ := Complex.I * (Real.pi : ℂ) * (n : ℂ)
  have e := (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)
  convert e.const_mul (thetaCoefficient t n : ℂ) using 1
  · funext x
    exact congrArg (fun u : ℂ => (thetaCoefficient t n : ℂ) * u) (nome_pow_eq_exp x n)
  · rw [modeTerm, weightedCoefficient, Nat.cast_mul, nome_pow_eq_exp]
    dsimp [a]
    ring

/-- The weighted numerator in the original evaluator is an actual
termwise derivative on the upper half-plane, not just from a truncated
series. The proof works on a smaller half-plane with uniform radius < 1. -/
theorem thetaSeriesCore_hasDerivAt (t : ℕ) {z : ℂ} (hz : z ∈ upper) :
    HasDerivAt (fun w => powerSeries (thetaCoefficient t) (exactNome w))
      ((Complex.I * (Real.pi : ℂ)) * powerSeries (weightedCoefficient t) (exactNome z)) z := by
  let y₀ : ℝ := z.im / 2
  let region : Set ℂ := {w | y₀ < w.im}
  let cap : ℝ := Real.exp (-Real.pi * y₀)
  have hy : 0 < z.im := hz
  have hcap : 0 < cap := Real.exp_pos _
  have hcap₁ : cap < 1 := by
    dsimp [cap, y₀]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (by linarith))
  have zmem : z ∈ region := by
    change z.im / 2 < z.im
    linarith
  have radial (w : ℂ) (hw : w ∈ region) : radius w ≤ cap := by
    unfold radius
    change Real.exp (-Real.pi * w.im) ≤ Real.exp (-Real.pi * y₀)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw.le (neg_nonpos.mpr Real.pi_pos.le))
  have hbase : Summable (fun n => modeTerm (thetaCoefficient t) (exactNome z) n) := by
    have geom := (summable_geometric_of_lt_one hcap.le hcap₁).mul_left (2 : ℝ)
    apply geom.of_norm_bounded
    intro n
    have hc : (thetaCoefficient t n : ℝ) ≤ 2 := by exact_mod_cast thetaCoefficient_le_two t n
    rw [modeTerm, norm_mul, norm_pow, norm_nome, Complex.norm_natCast]
    exact mul_le_mul hc (pow_le_pow_left₀ (radius_pos z).le (radial z zmem) n)
      (pow_nonneg (radius_pos z).le n) (by norm_num)
  have hweighted : Summable (fun n : ℕ => (2 * Real.pi) * ((n : ℝ) * cap ^ n)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by
      simpa [Real.norm_eq_abs, abs_of_nonneg hcap.le] using hcap₁)).summable.mul_left (2 * Real.pi)
  have ub (n : ℕ) (w : ℂ) (hw : w ∈ region) :
      ‖(Complex.I * (Real.pi : ℂ)) * modeTerm (weightedCoefficient t) (exactNome w) n‖ ≤
        (2 * Real.pi) * ((n : ℝ) * cap ^ n) := by
    have hc : (thetaCoefficient t n : ℝ) ≤ 2 := by exact_mod_cast thetaCoefficient_le_two t n
    have hpower := pow_le_pow_left₀ (radius_pos w).le (radial w hw) n
    simp only [modeTerm, weightedCoefficient, norm_mul, norm_pow, norm_nome,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
      Complex.norm_natCast, Nat.cast_mul, one_mul]
    calc
      _ ≤ Real.pi * ((n : ℝ) * 2 * cap ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)) hpower
            (pow_nonneg (radius_pos w).le n) (by positivity)) Real.pi_pos.le
      _ = _ := by ring
  unfold powerSeries
  rw [← tsum_mul_left]
  exact hasDerivAt_tsum_of_isPreconnected hweighted
    (isOpen_lt continuous_const Complex.continuous_im) ((convex_halfSpace_im_gt y₀).isPreconnected)
    (fun n w _ => mode_hasDerivAt t n w) ub zmem hbase zmem

private theorem logDeriv_thetaPrefactor_eq (t : ℕ) (z : ℂ) :
    logDeriv (thetaPrefactor t) z =
      (Complex.I * (Real.pi : ℂ)) * (if t = 1 then 0 else 1 / 4) := by
  by_cases h : t = 1
  · have eq : thetaPrefactor t = fun _ => (1 : ℂ) := funext fun _ => ite_eq_left h
    rw [eq]
    simp [h, logDeriv, Pi.div_apply]
  · have eq : thetaPrefactor t = quarterPrefactor := funext fun _ => ite_eq_right h
    rw [eq, logDeriv_quarterPrefactor, ite_eq_right h]
    simp only [div_eq_mul_inv, one_mul]

/-- The source's finite evaluator uses the correct logarithmic derivative
of its exact theta series. Only the named product/series identity is used
for non-vanishing; the numerator is independently differentiated. -/
theorem logDeriv_thetaSeries_eq (t : ℕ) (jacobi : JacobiSeriesIdentity t) {z : ℂ}
    (hz : z ∈ upper) :
    logDeriv (thetaSeries t) z = Complex.I * (Real.pi : ℂ) * thetaRatio t (exactNome z) := by
  have seriesNonzero : powerSeries (thetaCoefficient t) (exactNome z) ≠ 0 := by
    intro vanishes
    have h := thetaProduct_ne_zero t hz
    apply h
    rw [← jacobi hz, thetaSeries, vanishes, mul_zero]
  have hd := thetaSeriesCore_hasDerivAt t hz
  unfold thetaSeries
  rw [logDeriv_fun_mul (f := thetaPrefactor t)
    (g := fun x => powerSeries (thetaCoefficient t) (exactNome x))
    z (thetaPrefactor_ne_zero t z) seriesNonzero (thetaPrefactor_differentiable t z) hd.differentiableAt]
  rw [logDeriv_thetaPrefactor_eq, logDeriv, Pi.div_apply, hd.deriv, thetaRatio, mul_add, mul_div_assoc]
  exact add_comm _ _

/-- The exact formula already used at the 24 replay samples, evaluated
at arbitrary v. It is not a fresh choice of analytic D. -/
def seriesFormula (t : ℕ) (ell : ℝ) (v : ℂ) : ℂ :=
  let alpha := exactAlpha t ell
  let u := Complex.exp (alpha * v)
  exactLogRate alpha u +
    4 * exactDerivative alpha u * Complex.I * (Real.pi : ℂ) * thetaRatio t (exactNome (exactTau u))

theorem seriesFormula_at_sample (t : ℕ) (ell : ℝ) (j : ℤ) :
    seriesFormula t ell (Complex.I * (angle j : ℂ)) = exactSampleD t ell j := by
  have hu : Complex.exp (exactAlpha t ell * (Complex.I * (angle j : ℂ))) = exactU t ell j := by
    rw [exactU, mul_assoc]
  simp [seriesFormula, exactSampleD, hu]


/-- The geometry is used only for the centered fundamental rectangle.
Outside it Y can tend to zero; it would be wrong to assume the lower
bound on all imaginary translates. -/
def centralRectangle : Set ℂ := {v | v ∈ StripFourier.closedStrip ∧ |v.im| ≤ Real.pi}

/-- Reduce the vertical coordinate modulo 2π before applying the
pointwise estimate. The rectangular reduction uses the given periodic
analytic D, not periodicity of the Möbius parameter tau itself. -/
theorem pointwiseStrip_of_centralRectangle (D : ℂ → ℂ)
    (periodic : StripFourier.VerticallyPeriodic D)
    (bound : ∀ v ∈ centralRectangle, ‖D v‖ ≤ 3000) : StripFourier.PointwiseStripBound D := by
  intro z hz
  change |z.re| ≤ StripFourier.width at hz
  let p : ℝ := StripFourier.period
  have pp : 0 < p := by unfold p StripFourier.period; positivity
  let y : ℝ := toIcoMod pp (-Real.pi) z.im
  have hi := toIcoMod_mem_Ico pp (-Real.pi) z.im
  have hi' : -Real.pi ≤ y ∧ y < Real.pi := by
    change -Real.pi ≤ y ∧ y < -Real.pi + p at hi
    have rhs : -Real.pi + p = Real.pi := by unfold p StripFourier.period; ring
    simpa only [rhs] using hi
  have rep : StripFourier.point z.re y ∈ centralRectangle := by
    change |(StripFourier.point z.re y).re| ≤ StripFourier.width ∧
      |(StripFourier.point z.re y).im| ≤ Real.pi
    simp [StripFourier.point, Complex.mul_re, Complex.mul_im, abs_le]
    exact ⟨abs_le.mp hz, hi'.1, hi'.2.le⟩
  have trace : Function.Periodic (fun r : ℝ => D (StripFourier.point z.re r)) p := by
    intro r
    have inside : StripFourier.point z.re r ∈ StripFourier.closedStrip := by
      change |(StripFourier.point z.re r).re| ≤ StripFourier.width
      simpa [StripFourier.point, Complex.mul_re] using hz
    have step : StripFourier.point z.re (r + p) =
        StripFourier.point z.re r + (StripFourier.period : ℂ) * Complex.I := by
      unfold StripFourier.point p
      push_cast
      ring
    change D (StripFourier.point z.re (r + p)) = D (StripFourier.point z.re r)
    exact step ▸ periodic _ inside
  have same : D (StripFourier.point z.re y) = D z := by
    have translated := trace.sub_zsmul_eq (x := z.im) (toIcoDiv pp (-Real.pi) z.im)
    have zeq : StripFourier.point z.re z.im = z := Complex.re_add_im z
    simpa only [self_sub_toIcoDiv_zsmul, y, zeq] using translated
  rw [← same]
  exact bound _ rep

/-- The four original geometric estimates for the actual Möbius map
and its derivatives, all on the centered rectangle (lines 166–171). -/
def SourceGeometry (t : ℕ) (ell : ℝ) : Prop :=
  ∀ v ∈ centralRectangle,
    let alpha := exactAlpha t ell
    let u := Complex.exp (alpha * v)
    let Y := (exactTau u).im
    1 / 10 < Y ∧ Y ≤ 20 ∧ ‖exactDerivative alpha u‖ ≤ 3 * Y ∧ ‖exactLogRate alpha u‖ ≤ 7

theorem seriesFormula_norm_on_centralRectangle
    (t : ℕ) (ell : ℝ) (jacobi : JacobiSeriesIdentity t) (geometry : SourceGeometry t ell) :
    ∀ v ∈ centralRectangle, ‖seriesFormula t ell v‖ ≤ 3000 := by
  apply norm_on_of_thetaProduct centralRectangle t _ (tauCurve (exactAlpha t ell))
    (fun v => exactDerivative (exactAlpha t ell) (Complex.exp (exactAlpha t ell * v)))
    (fun v => exactLogRate (exactAlpha t ell) (Complex.exp (exactAlpha t ell * v)))
    (thetaSeries t) jacobi _ geometry
  intro v hv
  have hlow := (geometry v hv).1
  have hupper : tauCurve (exactAlpha t ell) v ∈ upper := by
    change 0 < (exactTau (Complex.exp (exactAlpha t ell * v))).im
    linarith
  rw [logDeriv_thetaSeries_eq t jacobi hupper]
  unfold seriesFormula tauCurve
  ring

/-- A single source-formula identity on the central rectangle gives
both the pointwise Fourier input and the 24 sample identifications.
The product-series identity and exact rectangle geometry remain explicit. -/
theorem pointwiseStrip_of_seriesFormula (t : ℕ) (ell : ℝ)
    (D : ℂ → ℂ) (periodic : StripFourier.VerticallyPeriodic D)
    (agrees : Set.EqOn D (seriesFormula t ell) centralRectangle)
    (jacobi : JacobiSeriesIdentity t) (geometry : SourceGeometry t ell) :
    StripFourier.PointwiseStripBound D := by
  refine pointwiseStrip_of_centralRectangle D periodic (fun v hv => ?_)
  rw [agrees hv]
  exact seriesFormula_norm_on_centralRectangle t ell jacobi geometry v hv

theorem agreesReplay_of_agreesOn_centralRectangle (t : ℕ) (ell : ℝ) (D : ℂ → ℂ)
    (agrees : Set.EqOn D (seriesFormula t ell) centralRectangle) :
    StripFourier.AgreesWithReplaySamples D t ell := by
  intro j hj
  have hj' : (j : ℝ) < 24 := by exact_mod_cast Finset.mem_range.mp hj
  have lower : -Real.pi ≤ fourierSampleAngle24 j := by
    unfold fourierSampleAngle24
    nlinarith [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
  have higher : fourierSampleAngle24 j ≤ Real.pi := by
    unfold fourierSampleAngle24
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hj'.le)]
  have inside : StripFourier.point 0 (fourierSampleAngle24 j) ∈ centralRectangle := by
    change |(StripFourier.point 0 (fourierSampleAngle24 j)).re| ≤ StripFourier.width ∧
      |(StripFourier.point 0 (fourierSampleAngle24 j)).im| ≤ Real.pi
    simp [StripFourier.point, StripFourier.width, Complex.mul_re, Complex.mul_im, abs_le, lower, higher]
    norm_num
  have angleEq : fourierSampleAngle24 j = angle (FourierCheck.signedSample j) := by
    unfold fourierSampleAngle24 angle FourierCheck.signedSample
    push_cast
    ring
  rw [agrees inside, angleEq, FourierCheck.sourceSamples]
  have pointEq : StripFourier.point 0 (angle (FourierCheck.signedSample j)) =
      Complex.I * (angle (FourierCheck.signedSample j) : ℂ) := by
    simp [StripFourier.point, mul_comm]
  rw [pointEq, seriesFormula_at_sample]

end
end KiwiLean.R400.StripAmplitude
