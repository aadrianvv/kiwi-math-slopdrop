import KiwiLean.Wave56_7West
import Mathlib.Tactic

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westDescentCoeffs_six : westDescentCoeffs 6 2 = [1,35,168,168,35,1] := by
  cbv

#print axioms westDescentCoeffs_six
end KiwiLean.Wave56_7
