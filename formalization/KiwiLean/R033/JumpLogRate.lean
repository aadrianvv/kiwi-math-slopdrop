import KiwiLean.R033.JumpRemainderLimit
import KiwiLean.R033.JumpLinearLimit

/-! The shrinking-mesh logarithmic integral gives the predicted exponent when divided by twice pi. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jump_log_integral {h : ℝ} (hp : 0 < h) (h1 : h ≤ 1) :
    (∫ s in Ioc (0:ℝ) (π/h), -log (1 - jumpSymbol h s)) =
      (∫ s in Ioi (0:ℝ), truncTrace h s) + ∫ s in Ioc (0:ℝ) (π/h), jumpSymbol h s := by
  let f := fun s => traceRemainder (jumpSymbol h s)
  have int : IntegrableOn (truncTrace h) (Ioi 0) :=
    traceBudget_int.mono' (truncTrace_meas hp).aestronglyMeasurable (truncTrace_bound hp h1)
  have fi : IntegrableOn f (Ioc 0 (π/h)) := by
    have H := (integrable_indicator_iff measurableSet_Iic).mp int
    unfold IntegrableOn at H
    rw [Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic] at H
    exact H
  have P : (∫ s in Ioi (0:ℝ), truncTrace h s) = ∫ s in Ioc (0:ℝ) (π/h), f s := by
    rw [truncTrace,integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  rw [P,←integral_add fi (jumpSymbol_integral hp).1]
  exact integral_congr_ae (ae_of_all _ fun s => by simp [f,traceRemainder])

theorem jump_log_rate :
    Tendsto (fun h => (∫ s in Ioc (0:ℝ) (π/h), -log (1 - jumpSymbol h s)) / (2*π))
      (𝓝[>] 0) (𝓝 (3/16)) := by
  have H := (jump_remainder_limit.add jumpSymbol_linear_limit).div_const (2*π)
  rw [show (3*π/8 - 1/2 + 1/2)/(2*π) = 3/16 by field_simp; ring] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with h hp h1
  rw [jump_log_integral hp (le_of_lt h1)]

#print axioms jump_log_rate
end KiwiLean.R033
