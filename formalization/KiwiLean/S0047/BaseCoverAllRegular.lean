import KiwiLean.S0047.BaseCover8Closed
import KiwiLean.S0047.BaseCover9Closed
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem all_regular_staircases : ∀m:ℕ,8≤m→Cut.CyclicRegularLevel m :=
  Cut.regular_from_eight_nine verified_regular_8 verified_regular_9
#print axioms all_regular_staircases
end
end KiwiLean.S0047.BaseCert
