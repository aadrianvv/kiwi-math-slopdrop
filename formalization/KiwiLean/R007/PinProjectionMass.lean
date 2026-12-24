import KiwiLean.R007.PinReadouts
import KiwiLean.R007.LinearPinSupport
/-! Every nonempty projection interval has positive Gaussian mass even after restricting the position to the negative half-space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal Topology

theorem left_projection_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (({z : State | z 0 < 0}))) (leftRead ⁻¹' Icc l r) := linear_left_strip_pos h
theorem right_projection_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (({z : State | z 0 < 0}))) (rightRead ⁻¹' Icc l r) := linear_right_strip_pos h
#print axioms left_projection_pos
#print axioms right_projection_pos
end KiwiLean.R007.Gaussian
