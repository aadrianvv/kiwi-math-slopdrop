import KiwiLean.R400.FixedUnivalentResidues
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Analytic input and real endpoint for FIXED-COUNTS.md §5

The functions below are the actual first and second derivatives of
G on the π/2 disk. Differentiating the second gives the exact ODE
used for coefficient signs. A half-angle estimate suffices at the
real endpoint 1.30, avoiding a floating-point evaluation.
-/

namespace KiwiLean.R400.FixedComparisonGAnalytic

open Complex Set Filter Metric
open scoped Topology
open FixedUnivalentResidues
noncomputable section

def gPrime (z : ℂ) : ℂ :=
  -2*Complex.sin z*Complex.cos z*Complex.log (2*Complex.cos z) +
    z*((Complex.cos z)^2 - (Complex.sin z)^2)

def gSecond (z : ℂ) : ℂ :=
  -2*((Complex.cos z)^2 - (Complex.sin z)^2)*Complex.log (2*Complex.cos z) +
    1 - 4*z*Complex.sin z*Complex.cos z

theorem cos_re_positive {z : ℂ} (inside : ‖z‖ < Real.pi/2) : 0 < (Complex.cos z).re := by
  have x : |z.re| < Real.pi/2 := (Complex.abs_re_le_norm z).trans_lt inside
  have cp := Real.cos_pos_of_mem_Ioo (abs_lt.mp x)
  rw [Complex.cos_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.cos_ofReal_re,
    Complex.cosh_ofReal_re, Complex.cos_ofReal_im, Complex.cosh_ofReal_im, Complex.sin_ofReal_im,
    Complex.sinh_ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, mul_zero, zero_mul, add_zero, sub_zero]
  exact mul_pos cp (Real.cosh_pos _)

theorem cos_ne_zero_of_inside {z : ℂ} (inside : ‖z‖ < Real.pi/2) : Complex.cos z ≠ 0 := by
  intro zero
  simpa [zero] using cos_re_positive inside

private theorem log_cos_hasDerivAt {z : ℂ} (inside : ‖z‖ < Real.pi/2) :
    HasDerivAt (fun w => Complex.log (2*Complex.cos w)) (-Complex.sin z/Complex.cos z) z := by
  have re : 0 < (2*Complex.cos z).re := by
    rw [Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact mul_pos (by norm_num) (cos_re_positive inside)
  have loc : 2*Complex.cos z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl re)
  apply (((Complex.hasDerivAt_cos z).const_mul (2:ℂ)).clog loc).congr_deriv
  field_simp [cos_ne_zero_of_inside inside]

theorem comparisonG_hasDerivAt {z : ℂ} (inside : ‖z‖ < Real.pi/2) :
    HasDerivAt comparisonG (gPrime z) z := by
  have hc := Complex.hasDerivAt_cos z
  have hs := Complex.hasDerivAt_sin z
  have h := ((hc.pow 2).mul (log_cos_hasDerivAt inside)).add (((hasDerivAt_id z).mul hs).mul hc)
  apply h.congr_deriv
  simp [gPrime, Pi.pow_apply, Pi.mul_apply]
  field_simp [cos_ne_zero_of_inside inside]
  ring

theorem gPrime_hasDerivAt {z : ℂ} (inside : ‖z‖ < Real.pi/2) :
    HasDerivAt gPrime (gSecond z) z := by
  have hc := Complex.hasDerivAt_cos z
  have hs := Complex.hasDerivAt_sin z
  have two := (((hs.const_mul (-2:ℂ)).mul hc).mul (log_cos_hasDerivAt inside))
  have quadratic := (hc.pow 2).sub (hs.pow 2)
  have h := two.add ((hasDerivAt_id z).mul quadratic)
  apply h.congr_deriv
  simp [gSecond, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [cos_ne_zero_of_inside inside]
  linear_combination Complex.sin_sq_add_cos_sq z

theorem gSecond_hasDerivAt {z : ℂ} (inside : ‖z‖ < Real.pi/2) :
    HasDerivAt gSecond (-4*gPrime z-2*Complex.tan z) z := by
  have hc := Complex.hasDerivAt_cos z
  have hs := Complex.hasDerivAt_sin z
  have q := (hc.pow 2).sub (hs.pow 2)
  have left := (((q.const_mul (-2:ℂ)).mul (log_cos_hasDerivAt inside)).add_const (1:ℂ))
  have right := (((hasDerivAt_id z).const_mul (4:ℂ)).mul hs).mul hc
  have h := left.sub right
  apply h.congr_deriv
  simp [gPrime, Complex.tan, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp [cos_ne_zero_of_inside inside]
  linear_combination -2*Complex.sin z * (Complex.sin_sq_add_cos_sq z)

theorem diff_on_disk : DifferentiableOn ℂ comparisonG (ball (0:ℂ) (Real.pi/2)) := by
  intro z hz
  exact (comparisonG_hasDerivAt (by simpa only [mem_ball, dist_zero_right] using hz)).differentiableAt.differentiableWithinAt

theorem comparisonG_even (z : ℂ) : comparisonG (-z) = comparisonG z := by
  rw [comparisonG, comparisonG, Complex.cos_neg, Complex.sin_neg]
  ring

private theorem re_comparisonG_real (x : ℝ) (cosNonnegative : 0 ≤ Real.cos x) :
    (comparisonG (x:ℂ)).re =
      (Real.cos x)^2 * Real.log (2*Real.cos x) + x*Real.sin x*Real.cos x := by
  have logs : Complex.log (2*((Real.cos x : ℝ):ℂ)) = (Real.log (2*Real.cos x) : ℂ) := by
    rw [Complex.ofReal_log (by positivity : 0 ≤ 2*Real.cos x), Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [comparisonG, ← Complex.ofReal_cos, ← Complex.ofReal_sin, logs]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

private theorem real_endpoint_trig :
    6/25 < Real.cos (13/10) ∧ Real.cos (13/10) < 3/10 ∧ 9/10 < Real.sin (13/10) := by
  have cHalf := Real.one_sub_sq_div_two_le_cos (x := (13/20:ℝ))
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-(13/20)^2/2) cHalf 2
  have angle : Real.cos (13/10) = 2*(Real.cos (13/20))^2-1 := by
    rw [show (13/10:ℝ) = 2*(13/20) by norm_num, Real.cos_two_mul]
  have smaller (x : ℝ) (pos : 0 ≤ x) : x-|x|^3/6 ≤ Real.sin x := by
    have u := (abs_le.mp (Real.abs_sub_sin_le x)).2
    linarith
  have sHalf := smaller (13/20) (by norm_num)
  have sWhole := smaller (13/10) (by norm_num)
  have halfS : (3/5:ℝ) < Real.sin (13/20) := by norm_num at sHalf ⊢; linarith
  have halfSq : (3/5:ℝ)^2 < (Real.sin (13/20))^2 :=
    (sq_lt_sq₀ (by norm_num) (by linarith)).2 halfS
  have unity := Real.sin_sq_add_cos_sq (13/20)
  constructor
  · rw [angle]
    norm_num at sq ⊢
    linarith
  · constructor
    · rw [angle]
      norm_num at halfSq ⊢
      linarith
    · norm_num at sWhole ⊢
      linarith

/-- Exact rational lower comparison at the real endpoint.
The half-angle estimates give cos > .24, cos < .3, and sin > .9;
these deliberately loose bounds still certify G > .20. -/
theorem comparisonG_real_endpoint_gt : 1/5 < (comparisonG ((13/10:ℝ):ℂ)).re := by
  obtain ⟨cLo, cHi, sLo⟩ := real_endpoint_trig
  have c0 : 0 ≤ Real.cos (13/10) := by linarith
  rw [re_comparisonG_real _ c0]
  have log96 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 24/25)
  have log48 : -(3:ℝ)/4 < Real.log (12/25) := by
    rw [show (12/25:ℝ) = (1/2)*(24/25) by norm_num,
      Real.log_mul (by norm_num : (1/2:ℝ) ≠ 0) (by norm_num), one_div, Real.log_inv]
    have logTwo := Real.log_two_lt_d9
    norm_num at log96 ⊢
    linarith
  have logBound : -(3:ℝ)/4 < Real.log (2*Real.cos (13/10)) :=
    log48.trans (Real.log_lt_log (by norm_num) (by linarith))
  have logTerm : -(3/4:ℝ)*(3/10)^2 ≤
      (Real.cos (13/10))^2 * Real.log (2*Real.cos (13/10)) := by
    calc
      _ ≤ -(3/4:ℝ)*(Real.cos (13/10))^2 := by
        have p := pow_le_pow_left₀ c0 cHi.le 2
        linarith
      _ = (Real.cos (13/10))^2 * (-(3/4):ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [logBound]) (sq_nonneg _)
  have sineTerm : (13/10:ℝ)*(9/10)*(6/25) ≤
      (13/10)*Real.sin (13/10)*Real.cos (13/10) := by gcongr
  linarith

end
end KiwiLean.R400.FixedComparisonGAnalytic
