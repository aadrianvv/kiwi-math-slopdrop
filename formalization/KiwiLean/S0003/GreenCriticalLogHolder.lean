import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace KiwiLean.S0003

/-- The absolute d=3 parametrix convolution loses a logarithm. It is still
O(sqrt r) relative to the fundamental singularity. -/
theorem critical_log_holder {r : ℝ} (hr : 0 < r) :
    r * Real.log (1/r) ≤ 2 * Real.sqrt r := by
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have sq : (Real.sqrt r)^2 = r := Real.sq_sqrt hr.le
  have eq : 1/r = (1/Real.sqrt r)^2 := by rw [div_pow,one_pow,sq]
  rw [eq,Real.log_pow]
  have H := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
  have T : Real.log (1/Real.sqrt r) ≤ 1/Real.sqrt r := by linarith
  calc
    r * (2 * Real.log (1/Real.sqrt r)) ≤ r * (2 * (1/Real.sqrt r)) := by gcongr
    _ = 2*Real.sqrt r := by
      field_simp [hs.ne']
      nlinarith [sq]

#print axioms critical_log_holder
end KiwiLean.S0003
