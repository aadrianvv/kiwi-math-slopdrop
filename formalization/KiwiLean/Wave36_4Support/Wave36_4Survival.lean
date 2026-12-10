module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Topology
namespace KiwiLean.Wave36_4

/-- Integrating the joint survival density of the stationary first
positive particle with its first reverse jump. -/
theorem marginal_survival (y : ℝ) (hy : 0 ≤ y) :
    (∫ r : ℝ in Ioi 0, exp (-r) * exp (-((1+r)*y))) =
      exp (-y)/(1+y) := by
  have H (r : ℝ) : exp (-r)*exp (-((1+r)*y)) =
      exp (-y)*exp (-(1+y)*r) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  simp_rw [H,integral_const_mul,integral_exp_mul_Ioi (show -(1+y)<0 by linarith),mul_zero,exp_zero]
  field_simp [show (1+y:ℝ) ≠ 0 by linarith]

theorem marginal_survival_tends_to_zero :
    Filter.Tendsto (fun y : ℝ => exp (-y)/(1+y)) Filter.atTop (𝓝 0) := by
  have H := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hpos : Filter.Eventually (fun y : ℝ => 0 ≤ y) Filter.atTop :=
    Filter.eventually_ge_atTop 0
  have h0 : Filter.Eventually (fun y : ℝ => 0 ≤ exp (-y)/(1+y)) Filter.atTop := by
    filter_upwards [hpos] with y hy
    positivity
  have h1 : Filter.Eventually (fun y : ℝ => exp (-y)/(1+y) ≤ exp (-y)) Filter.atTop := by
    filter_upwards [hpos] with y hy
    exact div_le_self (exp_pos _).le (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H h0 h1

#print axioms marginal_survival
end KiwiLean.Wave36_4
