import KiwiLean.R033.JumpOrthogonality

/-! The linear term on the expanding principal interval converges by the derivative of the sign correlation at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jumpSymbol_linear_limit :
    Tendsto (fun h => ∫ s in Ioc (0:ℝ) (π/h), jumpSymbol h s) (𝓝[>] 0) (𝓝 (1/2)) := by
  have lim := (jumpTail_deriv 0).tendsto_slope_zero_right.mul_const (-π/2)
  have e : -2 * sechDensity 0 * (-π/2) = 1/2 := by
    rw [sechDensity,zero_div,cosh_zero]
    field_simp
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have id : jumpTail h = sechAlpha h 1 := by simpa using jumpTail_alpha hp.le 1
  have eq : jumpTail 0 = 1 := by simp [jumpTail]
  rw [(jumpSymbol_integral hp).2,zero_add,id,eq,smul_eq_mul,jumpWeight,ite_eq_left rfl]
  ring

#print axioms jumpSymbol_linear_limit
end KiwiLean.R033
