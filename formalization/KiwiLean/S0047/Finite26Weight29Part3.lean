import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows299 : List (List ℕ) := [[19,2,1,1,1,1,1],[19,2,2,1,1,1],[19,2,2,2,1],[19,3,1,1,1,1],[19,3,2,1,1],[19,3,2,2],[19,3,3,1],[19,4,1,1,1]]
theorem norm299 : (rows299.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos299 : (rows299.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg299 : (rows299.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
