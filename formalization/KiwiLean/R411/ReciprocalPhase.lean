import KiwiLean.R411.PositiveFrequencies
import KiwiLean.R411.OscillationChord

/-! # The reciprocal oscillatory integral for the fractional test -/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter KiwiLean.R411.Oscillation
open scoped ComplexConjugate

variable {n : ℕ} {g : ℕ → ℝ → ℝ} {z t y : ℝ} {φ : ℝ → ℝ}

/-- The nonoscillating attenuation left after extracting the square-root singularity. -/
noncomputable def attenuation (n : ℕ) (z y : ℝ) :=
  (√(1+y^(2*n)) * (1+(z*y)^2)^(3/4 : ℝ))⁻¹

noncomputable def reciprocalIntegrand (n : ℕ) (φ : ℝ → ℝ) (z t y : ℝ) :=
  attenuation n z y • ((√y)⁻¹ • wave (φ y - 1.5 * Real.arctan (z*y) + t/y))

private theorem multiplier_arg (hz : 0 < z) (hy : 0 < y) :
    ((z : ℂ) - I*(y⁻¹ : ℝ)).arg = Real.arctan (z*y) - π/2 := by
  let a := (z : ℂ) - I*(y⁻¹ : ℝ)
  have h : |a.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [a] using hz))
  have he := Real.arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2
  rw [Complex.tan_arg] at he
  have he' : a.im / a.re = -(z*y)⁻¹ := by
    simp only [a, sub_im, sub_re, ofReal_im, ofReal_re, I_mul_im, I_mul_re, neg_zero,
      sub_zero, zero_sub]
    field_simp
  rw [he', Real.arctan_neg, Real.arctan_inv_of_pos (mul_pos hz hy)] at he
  exact he.symm.trans (by ring)

private theorem multiplier_phase (hz : 0 < z) (hy : 0 < y) :
    fractionalMultiplier z y⁻¹ = (‖fractionalMultiplier z y⁻¹‖ : ℂ) *
      wave (3*π/4 - 1.5 * Real.arctan (z*y)) := by
  let a := (z : ℂ) - I*(y⁻¹ : ℝ)
  have ha : a ≠ 0 := by
    have hh : 0 < a.re := by simpa [a] using hz
    intro he
    simp [he] at hh
  let b := Complex.log a * (-(3/2) : ℂ)
  have hb : b.im = 3*π/4 - 1.5 * Real.arctan (z*y) := by
    unfold b
    rw [show (-(3/2) : ℂ) = ((-(3/2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_im, ofReal_im, ofReal_re, Complex.log_im]
    unfold a
    rw [multiplier_arg hz hy]
    ring
  have he : fractionalMultiplier z y⁻¹ = Complex.exp b := Complex.cpow_def_of_ne_zero ha _
  rw [he, ← hb, wave, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
    mul_comm I, Complex.re_add_im]

private theorem multiplier_amplitude (hy : 0 < y) :
    y^(-1-1 : ℝ) * ‖fractionalMultiplier z y⁻¹‖ =
      (√y)⁻¹ / (1+(z*y)^2)^(3/4 : ℝ) := by
  have he : ‖(z : ℂ) - I*(y⁻¹ : ℝ)‖ = √(1+(z*y)^2) / y := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, I_mul_re, I_mul_im, neg_zero, sub_zero,
      zero_sub, neg_sq]
    rw [show z^2 + (y⁻¹)^2 = (1+(z*y)^2)/y^2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hy.le]
  rw [fractionalMultiplier_norm, he, Real.div_rpow (by positivity) hy.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1/2 : ℝ)* -(3/2) = -(3/4) by norm_num, Real.rpow_neg (by positivity),
    div_eq_mul_inv, ← mul_assoc, mul_right_comm, ← div_eq_mul_inv,
    ← div_eq_mul_inv, ← Real.rpow_sub hy, show (-1-1 : ℝ) - -(3/2) = -(1/2) by norm_num,
    Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]

private theorem spectral_phase (hn : 0 < n) (hy : 0 < y)
    (hφ : ∀ y : ℝ, 0 < y → complexDenom n (I*y) =
      (‖complexDenom n (I*y)‖ : ℂ) * wave (φ y)) :
    (conj (complexDenom n (I*y)))⁻¹ = ((√(1+y^(2*n)) : ℂ))⁻¹ * wave (φ y) := by
  have hnorm : √(1+y^(2*n)) = ‖complexDenom n (I*y)‖ := by
    rw [← complexDenom_norm_sq hn, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  conv_lhs => rw [hφ y hy]
  simp [wave, ← Complex.exp_conj, Complex.exp_neg, mul_comm]

theorem reciprocal_substitution (hn : 0 < n) (hz : 0 < z) (hy : 0 < y)
    (hφ : ∀ y : ℝ, 0 < y → complexDenom n (I*y) =
      (‖complexDenom n (I*y)‖ : ℂ) * wave (φ y)) (t : ℝ) :
    (|(-1 : ℝ)| * y^(-1-1 : ℝ)) • fractionalSpectrum n z t (y^(-1 : ℝ)) =
      wave (3*π/4) * reciprocalIntegrand n φ z t y := by
  have he := congrArg Complex.ofReal (multiplier_amplitude (z := z) hy)
  rw [ofReal_mul, ofReal_div, ofReal_inv] at he
  rw [abs_neg, abs_one, one_mul, Real.rpow_neg_one, fractionalSpectrum, fractionalPhase,
    spectral_reciprocal hn hy, spectral_phase hn hy hφ, multiplier_phase hz hy,
    reciprocalIntegrand, attenuation, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    ofReal_inv, ofReal_inv, ofReal_mul, ofReal_inv]
  have hw : Complex.exp (I*(y : ℂ)⁻¹*t) *
      wave (3*π/4 - 1.5 * Real.arctan (z*y)) * wave (φ y) =
      wave (3*π/4) * wave (φ y - 1.5 * Real.arctan (z*y) + t/y) := by
    unfold wave
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [div_eq_mul_inv] at he
  calc
    _ = ((((√y : ℂ))⁻¹ * (((1+(z*y)^2)^(3/4 : ℝ) : ℝ) : ℂ)⁻¹) *
        ((√(1+y^(2*n)) : ℂ))⁻¹) *
        (Complex.exp (I*(y : ℂ)⁻¹*t) *
        wave (3*π/4 - 1.5 * Real.arctan (z*y)) * wave (φ y)) := by rw [← he]; ring
    _ = _ := by rw [hw, mul_inv_rev]; ring

theorem reciprocal_integral (hn : 0 < n) (hz : 0 < z)
    (hφ : ∀ y : ℝ, 0 < y → complexDenom n (I*y) =
      (‖complexDenom n (I*y)‖ : ℂ) * wave (φ y)) (t : ℝ) :
    IntegrableOn (reciprocalIntegrand n φ z t) (Ioi 0) ∧
    ‖∫ v in Ioi (0 : ℝ), fractionalSpectrum n z t v‖ =
      ‖∫ y in Ioi (0 : ℝ), reciprocalIntegrand n φ z t y‖ := by
  let f := fractionalSpectrum n z t
  let u := wave (3*π/4)
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have he : (fun y : ℝ => (|(-1 : ℝ)| * y^(-1-1 : ℝ)) • f (y^(-1 : ℝ)))
      =ᵐ[volume.restrict (Ioi 0)] fun y => u * reciprocalIntegrand n φ z t y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact reciprocal_substitution hn hz hy hφ t
  have hi := (integrableOn_Ioi_comp_rpow_iff f (by norm_num : (-1 : ℝ) ≠ 0)).mpr
    (fractionalSpectrum_integrable hn hz t).integrableOn
  have hu' := norm_pos_iff.mp (show 0 < ‖u‖ by rw [hu]; norm_num)
  constructor
  · apply ((hi.congr he).const_mul u⁻¹).congr
    filter_upwards with y
    rw [inv_mul_cancel_left₀ hu']
  · rw [← integral_comp_rpow_Ioi f (by norm_num : (-1 : ℝ) ≠ 0),
      integral_congr_ae he, integral_const_mul, norm_mul, hu, one_mul]

theorem FundamentalSolution.fractional_reciprocal (hg : FundamentalSolution n g)
    (hz : 0 < z) (ht : 0 ≤ t)
    (hφ : ∀ y : ℝ, 0 < y → complexDenom n (I*y) =
      (‖complexDenom n (I*y)‖ : ℂ) * wave (φ y)) :
    |fractionalTest g n z t| ≤ (1/π) * ‖∫ y in Ioi (0 : ℝ), reciprocalIntegrand n φ z t y‖ := by
  rw [← (reciprocal_integral hg.pos hz hφ t).2]
  exact hg.fractional_positive hz ht

#print axioms reciprocal_substitution
#print axioms FundamentalSolution.fractional_reciprocal

end KiwiLean.R411
