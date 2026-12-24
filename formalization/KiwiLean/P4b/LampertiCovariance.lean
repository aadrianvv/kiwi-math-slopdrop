import KiwiLean.P4b.PowerRemainder
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp

/-! The normalized integrated-fBM Lamperti covariance and its two
first-order differential identities. Only nonnegative lags are used. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def mode (h t : ℝ) : ℝ := exp (h*t)
def coeff (h : ℝ) := (1+h)/(1+2*h)
def R (h t : ℝ) : ℝ :=
  coeff h * (mode h t + mode (-h) t) +
  1/(2+4*h) * (mode (1+h) t * ((1-mode (-1) t)^(2+2*h) - 1) - mode (-(1+h)) t)

def K (h t : ℝ) : ℝ := coeff h * (mode (-h) t +
  mode (1+h) t * ((1+2*h)*mode (-1) t + (1-mode (-1) t)^(1+2*h) - 1))

def forcing (h t : ℝ) : ℝ := coeff h * (2-2*h) * mode (-h) t +
  h*(1+h)*mode (-(1-h)) t +
  coeff h * mode (1+h) t * powerRemainder (2*h) (mode (-1) t)

variable {h t : ℝ}

@[simp] theorem mode_zero (h : ℝ) : mode h 0 = 1 := by simp [mode]
theorem mode_pos (h t : ℝ) : 0 < mode h t := exp_pos _
theorem mode_lt_one (ht : 0 < t) : mode (-1) t < 1 := by
  simpa [mode] using exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
theorem mode_sum (a b t : ℝ) : mode (a+b) t = mode a t * mode b t := by
  rw [mode, add_mul, exp_add]; rfl

theorem dmode (h t : ℝ) : HasDerivAt (mode h) (h*mode h t) t := by
  refine ((hasDerivAt_id' t).const_mul h).exp.congr_deriv ?_
  unfold mode
  ring

theorem R_formula (hh : 0 < h) (ht : 0 ≤ t) :
    R h t = ((4+4*h)*cosh (h*t) - 2*cosh ((1+h)*t) +
      (2*sinh (t/2))^(2+2*h))/(2+4*h) := by
  have he : 2*sinh (t/2) = exp (t/2) * (1-mode (-1) t) := by
    rw [sinh_eq, mul_one_sub, mode, ← exp_add, show t/2 + -1*t = -(t/2) by ring]
    ring
  have hp : mode (-1) t ≤ 1 := by simpa [mode] using exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  rw [he, Real.mul_rpow (exp_pos _).le (sub_nonneg.mpr hp), ← Real.exp_mul,
    show t/2*(2+2*h) = (1+h)*t by ring, cosh_eq, cosh_eq]
  unfold R mode coeff
  simp only [neg_mul]
  field_simp
  ring

theorem R_zero (hh : 0 < h) : R h 0 = 1 := by
  rw [R_formula hh le_rfl]
  simp [Real.zero_rpow (show 2+2*h ≠ 0 by positivity)]
  field_simp
  ring

theorem K_zero (hh : 0 < h) : K h 0 = 1+h := by
  simp [K, coeff, Real.zero_rpow (show 1+2*h ≠ 0 by positivity)]
  field_simp

theorem R_continuous (hh : 0 < h) : Continuous (R h) := by
  unfold R mode
  fun_prop

theorem K_continuous (hh : 0 < h) : Continuous (K h) := by
  unfold K mode
  fun_prop

set_option maxHeartbeats 600000 in
theorem dR (hh : 0 < h) (ht : 0 < t) :
    HasDerivAt (R h) (K h t - (1+h)*R h t) t := by
  have hn := (sub_pos.mpr (mode_lt_one ht)).ne'
  have hp := ((dmode (-1) t).const_sub 1).rpow_const (p := 2+2*h) (.inl hn)
  refine ((((dmode h t).add (dmode (-h) t)).const_mul (coeff h)).add
    ((((dmode (1+h) t).mul (hp.sub_const 1)).sub (dmode (-(1+h)) t)).const_mul
      (1/(2+4*h)))).congr_deriv ?_
  unfold R K coeff
  rw [show 2+2*h-1 = 1+2*h by ring,
      show (1-mode (-1) t)^(2+2*h) =
        (1-mode (-1) t)^(1+2*h)*(1-mode (-1) t) by
        rw [← Real.rpow_add_one hn, show 1+2*h+1=2+2*h by ring],
      show mode h t = mode (1+h) t * mode (-1) t by
        rw [← mode_sum, show 1+h + -1 = h by ring]]
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem dK (hh : 0 < h) (ht : 0 < t) :
    HasDerivAt (K h) (forcing h t - (2-h)*K h t) t := by
  have hn := (sub_pos.mpr (mode_lt_one ht)).ne'
  have hp := ((dmode (-1) t).const_sub 1).rpow_const (p := 1+2*h) (.inl hn)
  have he := (((dmode (-1) t).const_mul (1+2*h)).add hp).sub_const 1
  refine (((dmode (-h) t).add ((dmode (1+h) t).mul he)).const_mul
      (coeff h)).congr_deriv ?_
  unfold K forcing coeff powerRemainder
  simp only [Pi.add_apply]
  rw [show 1+2*h-1 = 2*h by ring,
      show (1-mode (-1) t)^(1+2*h) =
        (1-mode (-1) t)^(2*h)*(1-mode (-1) t) by
        rw [← Real.rpow_add_one hn, add_comm (2*h) 1],
      show mode (-(1-h)) t = mode (1+h) t * mode (-1) t ^ 2 by
        rw [sq, ← mode_sum, ← mode_sum, show 1+h + (-1 + -1) = -(1-h) by ring]]
  field_simp
  ring

#print axioms R_formula
#print axioms dR
#print axioms dK
end
end KiwiLean.P4b
