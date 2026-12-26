import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows259 : List (List ℕ) := [[13,3,2,2,1,1,1,1,1,1],[13,3,2,2,2,1,1,1,1],[13,3,2,2,2,2,1,1],[13,3,2,2,2,2,2],[13,3,3,1,1,1,1,1,1,1],[13,3,3,2,1,1,1,1,1],[13,3,3,2,2,1,1,1],[13,3,3,2,2,2,1]]
theorem norm259 : (rows259.map (sourceTerm 26 X)).sum = (2680949884032516096000000 : ℤ) := by decide +kernel
theorem pos259 : (rows259.map (finiteEnergyTerm 26 X true)).sum = (5874497385892049269555200000 : ℤ) := by decide +kernel
theorem neg259 : (rows259.map (finiteEnergyTerm 26 X false)).sum = (9263218039309149614899200000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
