import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows199 : List (List ℕ) := [[10,4,3,3,2,1,1,1,1],[10,4,3,3,2,2,1,1],[10,4,3,3,2,2,2],[10,4,3,3,3,1,1,1],[10,4,3,3,3,2,1],[10,4,3,3,3,3],[10,4,4,1,1,1,1,1,1,1,1],[10,4,4,2,1,1,1,1,1,1]]
theorem norm199 : (rows199.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos199 : (rows199.map (finiteEnergyTerm 26 X true)).sum = (1089569599858846397491200000 : ℤ) := by decide +kernel
theorem neg199 : (rows199.map (finiteEnergyTerm 26 X false)).sum = (1089569599858846397491200000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
