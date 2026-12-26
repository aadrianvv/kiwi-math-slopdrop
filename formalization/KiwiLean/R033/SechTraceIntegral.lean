import KiwiLean.R033.LogGeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact evaluation of the positive-frequency logarithmic integral for the sech symbol. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Real Filter
open scoped Topology

theorem sech_log_split {x : ℝ} (xp : 0 < x) :
    -log (1 - (cosh (π*x))⁻¹) =
      2 * logGeometric π x + logGeometric (2*π) x - logGeometric (4*π) x := by
  let q := exp (-π*x)
  have qp : 0 < q := exp_pos _
  have small : q < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) xp)
  have a : 0 < 1-q := by linarith
  have b : 0 < 1-q^2 := by nlinarith
  have c : 0 < 1-q^4 := by nlinarith [sq_nonneg q]
  have e : 1 - (cosh (π*x))⁻¹ = (1-q)^2 * (1-q^2) / (1-q^4) := by
    have d : cosh (π*x) = (q⁻¹ + q)/2 := by
      unfold q
      rw [cosh_eq,neg_mul,exp_neg,inv_inv]
    rw [d]
    field_simp
    ring
  have d2 : exp (-(2*π)*x) = q^2 := by unfold q; rw [← exp_nat_mul]; push_cast; congr 1;ring
  have d4 : exp (-(4*π)*x) = q^4 := by unfold q; rw [← exp_nat_mul]; push_cast; congr 1;ring
  unfold logGeometric
  rw [d2,d4,e,log_div (by positivity) c.ne',log_mul (by positivity) b.ne',log_pow]
  unfold q
  push_cast
  ring

theorem sech_trace_integral :
    (∫ x in Ioi (0 : ℝ), -log (1 - (cosh (π*x))⁻¹)) = 3*π/8 := by
  have a := (logGeometric_integrable pi_pos).const_mul 2
  have b := logGeometric_integrable (by positivity : 0 < 2*π)
  have c := logGeometric_integrable (by positivity : 0 < 4*π)
  calc
    _ = ∫ x in Ioi (0 : ℝ), 2 * logGeometric π x + logGeometric (2*π) x -
        logGeometric (4*π) x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using sech_log_split hx
    _ = _ := by
      rw [integral_sub (f:=fun x => 2 * logGeometric π x + logGeometric (2*π) x) (a.add b) c,integral_add a b,integral_const_mul,
        logGeometric_integral pi_pos,logGeometric_integral (by positivity),
        logGeometric_integral (by positivity)]
      field_simp
      ring

#print axioms sech_trace_integral
end KiwiLean.R033
