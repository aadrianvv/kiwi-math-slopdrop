import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
/-! An error bound plus a true global sign test yields an upper reference wall. -/
namespace KiwiLean.R033
theorem lower_reference_by_error {x y d:ℝ}(a:|x-y|≤d)(h:x≤0):y≤d:=by
  linarith only [(abs_le.mp a).1,h]
#print axioms lower_reference_by_error
end KiwiLean.R033