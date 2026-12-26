import KiwiLean.R033.JumpAbsLog
import KiwiLean.R033.JumpCoeff

/-! The normalized logarithmic integral is the generating series for unrestricted return probabilities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def jumpRate (h : ℝ) :=
  (∫ s in Ioc (0:ℝ) (π/h), -log (1 - jumpSymbol h s)) / (2*π)

theorem jump_interval_series {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) :
    HasSum (fun m : ℕ => ∫ s in Ioc (0:ℝ) (π/h), jumpSymbol h s ^ (m+1) / (m+1))
      (∫ s in Ioc (0:ℝ) (π/h), -log (1 - jumpSymbol h s)) := by
  let S := Ioc (0:ℝ) (π/h)
  let g := fun m : ℕ => fun s : ℝ => |jumpSymbol h s| ^ (m+1) / (m+1)
  have gs (s) (e : s ∈ S) : HasSum (fun m => g m s) (-log (1 - |jumpSymbol h s|)) :=
    hasSum_pow_div_log_of_abs_lt_one ((abs_abs _).trans_lt (jump_abs_lt hp hh e))
  refine hasSum_integral_of_dominated_convergence g ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (((jumpSymbol_cont hp).pow _).div_const _).aestronglyMeasurable
  · intro n
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (gs s hs).summable
  · refine (jump_abs_log_int hp hh).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (gs s hs).tsum_eq.symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
      hasSum_pow_div_log_of_abs_lt_one (jump_abs_lt hp hh hs)

theorem jump_return_series {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) :
    HasSum (fun m : ℕ => jumpCoeff h (m+1) 0 / (m+1)) (2*h*jumpRate h) := by
  have sm := (jump_interval_series hp hh).mul_left (h/π)
  unfold jumpRate
  rw [show ∀ x : ℝ, 2*h*(x/(2*π)) = h/π*x from fun x => by ring]
  refine sm.congr_fun ?_
  intro m
  simp only [jumpCoeff,jumpMode,Int.cast_zero,zero_mul,cos_zero,mul_one,integral_div]
  ring

#print axioms jump_return_series
end KiwiLean.R033
