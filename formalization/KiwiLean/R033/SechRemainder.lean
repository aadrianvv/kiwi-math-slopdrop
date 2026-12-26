import KiwiLean.R033.TraceBudget
import KiwiLean.R033.JumpKernel
import KiwiLean.R033.SechTraceIntegral

/-! The nonlinear remainder contributes exactly the sech logarithmic integral minus its first moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem sechDensity_half : (∫ x in Ioi (0:ℝ), sechDensity x) = 1/2 := by
  have neg := integral_comp_neg_Iic 0 sechDensity
  have id (x : ℝ) : sechDensity (-x) = sechDensity x := by
    rw [sechDensity,sechDensity,neg_div,cosh_neg]
  simp only [id,neg_zero] at neg
  have sum := intervalIntegral.integral_Iic_add_Ioi (b:=0) sechDensity_int.integrableOn sechDensity_int.integrableOn
  rw [sechDensity_mass,neg] at sum
  linarith

theorem sech_symbol_mass : (∫ x in Ioi (0:ℝ), (cosh (π*x))⁻¹) = 1/2 := by
  have e (x : ℝ) : (cosh (π*x))⁻¹ = (2*π) * sechDensity (2*π*x) := by
    rw [sechDensity,show 2*π*x/2 = π*x by ring]
    have hp := Real.pi_pos
    field_simp
  simp_rw [e]
  rw [integral_const_mul,integral_comp_mul_left_Ioi sechDensity 0
    (by positivity : 0 < 2*π),mul_zero,sechDensity_half,smul_eq_mul]
  field_simp

theorem sech_remainder_mass :
    (∫ x in Ioi (0:ℝ), traceRemainder (cosh (π*x))⁻¹) = 3*π/8 - 1/2 := by
  have hi {f : ℝ → ℝ} {a : ℝ} (pos : 0 < a) (val : (∫ x in Ioi 0, f x) = a) :
      IntegrableOn f (Ioi 0) := by
    by_contra fail
    exact pos.ne (by rw [←val,integral_undef fail])
  unfold traceRemainder
  rw [integral_sub (hi (by positivity) sech_trace_integral) (hi (by positivity) sech_symbol_mass),
    sech_trace_integral,sech_symbol_mass]

#print axioms sech_remainder_mass
end KiwiLean.R033
