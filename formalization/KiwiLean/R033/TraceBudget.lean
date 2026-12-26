import KiwiLean.R033.LogGeometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A single integrable majorant for the nonlinear part of the logarithm. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Real Filter
open scoped Topology Real

def traceRemainder (u : ℝ) := -log (1-u) - u

def traceBudget (s : ℝ) := 16 * (1+s^2)⁻¹ + 2 * logGeometric 1 s

theorem traceBudget_int : IntegrableOn traceBudget (Ioi 0) :=
  ((integrable_inv_one_add_sq.integrableOn).const_mul 16).add
    ((logGeometric_integrable one_pos).const_mul 2)

theorem traceBudget_base {s : ℝ} (sp : 0 < s) : 16 * (1+s^2)⁻¹ ≤ traceBudget s := by
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_)
  rw [logGeometric,neg_one_mul,neg_nonneg]
  exact log_nonpos (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
    (sub_le_self _ (exp_pos _).le)

theorem traceBudget_high {s u : ℝ} (hs : 1 ≤ s) (hu : |u| ≤ 1/(2*s)) :
    |traceRemainder u| ≤ traceBudget s := by
  have sp := zero_lt_one.trans_le hs
  have half : |u| ≤ 1/2 := hu.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have small : |u| < 1 := by linarith
  have est := abs_log_sub_add_sum_range_le small 1
  norm_num at est
  rw [traceRemainder,show -log (1-u)-u = -(u+log (1-u)) by ring,abs_neg]
  refine est.trans (le_trans ?_ (traceBudget_base sp))
  calc
    _ ≤ (1/(2*s))^2 / (1/2) := by
      rw [← sq_abs u]
      gcongr
      linarith
    _ ≤ _ := by
      field_simp
      nlinarith

theorem traceBudget_low {s u : ℝ} (sp : 0 < s) (hs : s ≤ 1) (hu : |u| ≤ 1)
    (gap : s^2/8 ≤ 1-u) : |traceRemainder u| ≤ traceBudget s := by
  have t : 0 < 1-u := lt_of_lt_of_le (by positivity) gap
  have e : -log s ≤ logGeometric 1 s := by
    unfold logGeometric
    rw [neg_one_mul]
    exact neg_le_neg (log_le_log (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
      (by linarith [add_one_le_exp (-s)]))
  have L := log_le_log (by positivity) gap
  rw [log_div (by positivity) (by norm_num),log_pow] at L
  push_cast at L
  have B : 8 ≤ 16 * (1+s^2)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith
  have H := (abs_le.mp hu).1
  unfold traceRemainder traceBudget
  rw [abs_of_nonneg (by linarith only [log_le_sub_one_of_pos t])]
  linarith only [e,H,B,L,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

#print axioms traceBudget_low
#print axioms traceBudget_high
end KiwiLean.R033
