module

public import KiwiLean.R400.StripAmplitude
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# R400 §5: geometry of the actual Möbius map on the central rectangle

Source PROOF.md:166–172. The crucial denominator is C - sin ψ,
where C = cosh(Re(alpha*v)). The two squared distances to ±i share
the same factor 2 exp(Re(alpha*v)); their quotient controls the
logarithmic derivative of tau'. The range of the imaginary coordinate
uses the centered rectangle, not all its translates.
-/

namespace KiwiLean.R400.StripGeometry

open IntervalReplay SampleD StripAmplitude
noncomputable section

/-- A rational upper bracket for the geometric length; five positive
terms of cosh at the rational endpoint suffice. -/
theorem length_lt {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    ell < 2293 / 1000 := by
  let b : ℝ := 2293 / 1000
  have hb : 0 ≤ b := by norm_num [b]
  have series := (Real.hasSum_cosh b).summable.sum_le_tsum (Finset.range 5)
    (fun (n : ℕ) _ => show 0 ≤ b ^ (2 * n) / (↑(2 * n).factorial : ℝ) by positivity)
  rw [(Real.hasSum_cosh b).tsum_eq] at series
  have exactLower : 5 < ∑ i ∈ Finset.range 5, b ^ (2 * i) / (↑(2 * i).factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, b, Nat.factorial]
  have growth := exactLower.trans_le series
  rw [← value, Real.cosh_lt_cosh, abs_of_nonneg nonneg, abs_of_nonneg hb] at growth
  exact growth

/-- The three double-angle steps give a wholly rational lower bound
for cos ψ in the needed angular window. -/
theorem quarter_lt_cos {ψ : ℝ} (wide : |ψ| ≤ 263 / 200) : 1 / 4 < Real.cos ψ := by
  let a : ℝ := 263 / 1600
  let b : ℝ := 1 - a ^ 2 / 2
  let c : ℝ := 2 * b ^ 2 - 1
  let d : ℝ := 2 * c ^ 2 - 1
  have u : |ψ / 8| ≤ a := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    dsimp [a]
    linarith
  have sqBound : (ψ / 8) ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (ψ / 8)) u 2
    rwa [sq_abs] at this
  have h1 : b ≤ Real.cos (ψ / 8) := by
    dsimp [b]
    linarith [Real.one_sub_sq_div_two_le_cos (x := ψ / 8)]
  have dbl {x lower : ℝ} (lo : 0 ≤ lower) (h : lower ≤ Real.cos x) :
      2 * lower ^ 2 - 1 ≤ Real.cos (2 * x) := by
    rw [Real.cos_two_mul]
    linarith [pow_le_pow_left₀ lo h 2]
  have h2 : c ≤ Real.cos (ψ / 4) := by
    have step := dbl (show 0 ≤ b by norm_num [a, b]) h1
    rw [show 2 * (ψ / 8) = ψ / 4 by ring] at step
    exact step
  have h3 : d ≤ Real.cos (ψ / 2) := by
    have step := dbl (show 0 ≤ c by norm_num [a, b, c]) h2
    rw [show 2 * (ψ / 4) = ψ / 2 by ring] at step
    exact step
  have h4 := dbl (show 0 ≤ d by norm_num [a, b, c, d]) h3
  rw [show 2 * (ψ / 2) = ψ by ring] at h4
  exact (show (1 / 4 : ℝ) < 2 * d ^ 2 - 1 by norm_num [a, b, c, d]).trans_le h4

private theorem signedRate_bounds (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell)
    (v : ℂ) :
    ‖exactAlpha t ell‖ = ell / Real.pi ∧
      |(exactAlpha t ell * v).re| = ell / Real.pi * |v.im| ∧
      |(exactAlpha t ell * v).im| = ell / Real.pi * |v.re| := by
  have unit : |((caseSign t : ℤ) : ℝ)| = 1 := by
    by_cases h : t = 1 <;> simp [caseSign, h]
  have rate : |((caseSign t : ℤ) : ℝ) * ell / Real.pi| = ell / Real.pi := by
    rw [abs_div, abs_mul, unit, one_mul, abs_of_nonneg nonneg, abs_of_nonneg Real.pi_pos.le]
  constructor
  · rw [exactAlpha, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, rate]
  · constructor
    · simp [exactAlpha, Complex.mul_re, Complex.mul_im, abs_mul, rate]
    · simp [exactAlpha, Complex.mul_re, Complex.mul_im, abs_mul, rate]

/-- Shared denominator identity for the exponential chart. -/
theorem exp_offset_squared (w : ℂ) :
    ‖Complex.exp w - Complex.I‖ ^ 2 =
        2 * Real.exp w.re * (Real.cosh w.re - Real.sin w.im) ∧
      ‖Complex.exp w + Complex.I‖ ^ 2 =
        2 * Real.exp w.re * (Real.cosh w.re + Real.sin w.im) := by
  have eInv : Real.exp w.re * Real.exp (-w.re) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hC : 2 * Real.exp w.re * Real.cosh w.re = Real.exp w.re ^ 2 + 1 := by
    rw [Real.cosh_eq]
    nlinarith
  have angular :
      (Real.exp w.re * Real.cos w.im) ^ 2 + (Real.exp w.re * Real.sin w.im) ^ 2 =
        Real.exp w.re ^ 2 := by
    calc
      _ = Real.exp w.re ^ 2 * (Real.cos w.im ^ 2 + Real.sin w.im ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  constructor
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, sub_zero, Complex.exp_re, Complex.exp_im]
    nlinarith
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, add_zero, Complex.exp_re, Complex.exp_im]
    nlinarith

private theorem denominator_nonzero (w : ℂ)
    (hd : 0 < Real.cosh w.re - Real.sin w.im) :
    Complex.exp w - Complex.I ≠ 0 := by
  intro h
  have positive := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos w.re)) hd
  rw [← (exp_offset_squared w).1, h] at positive
  simp at positive

/-- The imaginary part of the actual tau, equation preceding line 169. -/
theorem tau_im_of_exp (w : ℂ) (hd : 0 < Real.cosh w.re - Real.sin w.im) :
    (exactTau (Complex.exp w)).im =
      Real.sqrt 6 * Real.cos w.im / (Real.cosh w.re - Real.sin w.im) := by
  have quotient : ((Complex.exp w + Complex.I) / (Complex.exp w - Complex.I)).im =
      Real.cos w.im / (Real.cosh w.re - Real.sin w.im) := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq, (exp_offset_squared w).1]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, add_zero, sub_zero, Complex.exp_re]
    field_simp [ne_of_gt (Real.exp_pos w.re), ne_of_gt hd]
    ring
  rw [exactTau, mul_div_assoc, Complex.add_im, Complex.mul_im, quotient]
  simp [mul_div_assoc]

/-- Exact norm of the derivative factor, retaining the common
denominator rather than taking a square root. -/
theorem derivative_norm_of_exp (alpha w : ℂ) (hd : 0 < Real.cosh w.re - Real.sin w.im) :
    ‖exactDerivative alpha (Complex.exp w)‖ =
      Real.sqrt 6 * ‖alpha‖ / (Real.cosh w.re - Real.sin w.im) := by
  rw [exactDerivative, norm_div, norm_mul (Complex.exp w - Complex.I) (Complex.exp w - Complex.I),
    ← pow_two, (exp_offset_squared w).1]
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, mul_one]
  field_simp [ne_of_gt (Real.exp_pos w.re), ne_of_gt hd]

/-- The ratio square controlling the second derivative. -/
theorem ratio_norm_sq_of_exp (w : ℂ) (hd : 0 < Real.cosh w.re - Real.sin w.im) :
    ‖(Complex.exp w + Complex.I) / (Complex.exp w - Complex.I)‖ ^ 2 =
      (Real.cosh w.re + Real.sin w.im) / (Real.cosh w.re - Real.sin w.im) := by
  rw [norm_div, div_pow, (exp_offset_squared w).1, (exp_offset_squared w).2]
  field_simp [ne_of_gt (Real.exp_pos w.re), ne_of_gt hd]

theorem logRate_norm (alpha u : ℂ) (nonzero : u - Complex.I ≠ 0) :
    ‖exactLogRate alpha u‖ = ‖alpha‖ * ‖(u + Complex.I) / (u - Complex.I)‖ := by
  have equation : 1 - 2 * u / (u - Complex.I) = -((u + Complex.I) / (u - Complex.I)) := by
    field_simp
    ring
  simp [exactLogRate, equation]

/-- All four input inequalities, for the exact designated tau and
derivative factors, are now supplied from cosh ell = 5. -/
theorem sourceGeometry (t : ℕ) {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5) :
    SourceGeometry t ell := by
  intro v hv
  let alpha := exactAlpha t ell
  let w := alpha * v
  let u := Complex.exp w
  let C := Real.cosh w.re
  let c := Real.cos w.im
  let s := Real.sin w.im
  let d := C - s
  change 1 / 10 < (exactTau u).im ∧ (exactTau u).im ≤ 20 ∧
    ‖exactDerivative alpha u‖ ≤ 3 * (exactTau u).im ∧ ‖exactLogRate alpha u‖ ≤ 7
  have hbar := length_lt nonneg value
  have hpi := Real.pi_gt_d2
  have kNonneg : 0 ≤ ell / Real.pi := div_nonneg nonneg Real.pi_pos.le
  have kBound : ell / Real.pi ≤ 3 / 4 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have angleBound : (ell / Real.pi) * (9 / 5) ≤ 263 / 200 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  obtain ⟨hNorm, hRe, hIm⟩ := signedRate_bounds t nonneg v
  have imBound : |w.im| ≤ 263 / 200 := by
    change |(exactAlpha t ell * v).im| ≤ _
    rw [hIm]
    exact (mul_le_mul_of_nonneg_left hv.1 kNonneg).trans angleBound
  have reBound : |w.re| ≤ ell := by
    change |(exactAlpha t ell * v).re| ≤ ell
    rw [hRe]
    exact (mul_le_mul_of_nonneg_left hv.2 kNonneg).trans_eq
      (div_mul_cancel₀ _ Real.pi_pos.ne')
  have hC : 1 ≤ C := Real.one_le_cosh _
  have hC5 : C ≤ 5 := by
    change Real.cosh w.re ≤ 5
    rw [← value, Real.cosh_le_cosh, abs_of_nonneg nonneg]
    exact reBound
  have hc : 1 / 4 < c := quarter_lt_cos imBound
  have hs : -1 ≤ s ∧ s ≤ 1 := ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have trig : c ^ 2 = (1 - s) * (1 + s) := by
    have h := Real.cos_sq_add_sin_sq w.im
    change c ^ 2 + s ^ 2 = 1 at h
    nlinarith
  have hd1 : 1 - s ≤ d := by dsimp [d]; linarith
  have hdSq : c ^ 2 ≤ 2 * d := by
    rw [trig]
    simpa [mul_comm] using
      mul_le_mul hd1 (show 1 + s ≤ 2 by linarith [hs.2])
        (show 0 ≤ 1 + s by linarith [hs.1]) (show 0 ≤ d by linarith [hs.2])
  have hcsq := pow_lt_pow_left₀ hc (by norm_num : (0 : ℝ) ≤ 1 / 4) (by decide : (2 : ℕ) ≠ 0)
  have hd : 0 < d := by linarith
  have hdlo : 1 / 32 ≤ d := by linarith
  have hdhi : d ≤ 6 := by dsimp [d]; linarith [hs.1]
  have sqrtLo : 12 / 5 < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have sqrtHi : Real.sqrt 6 ≤ 5 / 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have tau : (exactTau u).im = Real.sqrt 6 * c / d := tau_im_of_exp w hd
  constructor
  · rw [tau, lt_div_iff₀ hd]
    have hn : 3 / 5 < Real.sqrt 6 * c := by
      calc
        _ = (12 / 5 : ℝ) * (1 / 4) := by norm_num
        _ < Real.sqrt 6 * (1 / 4) := mul_lt_mul_of_pos_right sqrtLo (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left hc.le (Real.sqrt_nonneg _)
    linarith
  constructor
  · rw [tau, div_le_iff₀ hd]
    have hcPos : 0 < c := by linarith
    apply (mul_le_mul_iff_right₀ hcPos).mp
    calc
      c * (Real.sqrt 6 * c) = Real.sqrt 6 * c ^ 2 := by ring
      _ ≤ (5 / 2) * (2 * d) :=
        mul_le_mul sqrtHi hdSq (sq_nonneg _) (by norm_num)
      _ ≤ c * (20 * d) := by nlinarith [mul_nonneg hd.le (show 0 ≤ c - 1 / 4 by linarith)]
  constructor
  · rw [derivative_norm_of_exp alpha w hd, tau, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd.le
    rw [show ‖alpha‖ = ell / Real.pi from hNorm]
    have hk : ell / Real.pi ≤ 3 * c := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (6 : ℝ))]
  · rw [logRate_norm alpha u (denominator_nonzero w hd), show ‖alpha‖ = ell / Real.pi from hNorm]
    have numeratorBound : C + s ≤ 81 * d := by
      have eq : C + s = d + 2 * s := by dsimp [d]; ring
      rw [eq]
      linarith [hs.2]
    have ratioBound : ‖(u + Complex.I) / (u - Complex.I)‖ ≤ 9 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)).mp
      rw [ratio_norm_sq_of_exp w hd]
      exact (div_le_iff₀ hd).mpr (by linarith)
    exact (mul_le_mul kBound ratioBound (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- The analytic strip input now needs no standalone geometric
assumption: only the actual D identity, periodicity and Jacobi identity. -/
theorem pointwiseStrip_of_jacobiIdentity (t : ℕ) {ell : ℝ}
    (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    (D : ℂ → ℂ) (periodic : StripFourier.VerticallyPeriodic D)
    (agrees : Set.EqOn D (seriesFormula t ell) centralRectangle)
    (jacobi : JacobiSeriesIdentity t) : StripFourier.PointwiseStripBound D :=
  pointwiseStrip_of_seriesFormula t ell D periodic agrees jacobi (sourceGeometry t nonneg value)

end
end KiwiLean.R400.StripGeometry
