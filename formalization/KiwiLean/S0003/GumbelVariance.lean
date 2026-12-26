import Mathlib.Probability.Moments.Variance
import KiwiLean.S0003.GumbelReflection
import KiwiLean.S0003.GumbelMean
import KiwiLean.S0003.GumbelProduct

/-! Exact second moment and variance of the limiting law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Gumbel
open Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

theorem second_moment : (∫ t, value t ^ 2 ∂law) = Real.eulerMascheroniConstant^2 + π^2/6 := by
  let f := mgf value law
  have sm : ContDiffAt ℝ 3 f 0 := (analyticAt_mgf around).contDiffAt
  have sm' : ContDiffAt ℝ 3 (fun x => f (-x)) 0 :=
    (show ContDiffAt ℝ 3 f (-(0:ℝ)) by simpa using sm).comp 0 contDiffAt_id.neg
  have f0 : f 0 = 1 := by simp [f]
  have E := sine_product (g := (fun x => f (-x)) * f) (sm'.mul sm) (by simp [f0]) reflect
  have d2 : ContDiffAt ℝ 2 f 0 := sm.of_le (by norm_num)
  rw [second_product d2 f0] at E
  have one : iteratedDeriv 1 f 0 = Real.eulerMascheroniConstant := by
    exact (iteratedDeriv_mgf_zero around 1).trans (by rw [pow_one]; exact mean)
  have two : iteratedDeriv 2 f 0 = ∫ t, value t ^ 2 ∂law := iteratedDeriv_mgf_zero around 2
  rw [one,two] at E
  linarith

lemma square (x : ℝ) : |x| ^ (2:ℝ) = x ^ 2 := by rw [Real.rpow_two, sq_abs]

theorem variance_eq : variance value law = π^2/6 := by
  have H := (absolute (by norm_num : (0:ℝ) < 2)).1
  simp only [square] at H
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq measurable.aestronglyMeasurable).mpr H)]
  change (∫ t, value t ^ 2 ∂law) - (∫ t, value t ∂law) ^ 2 = _
  rw [second_moment, mean]
  ring

#print axioms second_moment
#print axioms variance_eq
end KiwiLean.S0003.Gumbel
