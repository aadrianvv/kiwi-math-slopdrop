import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows209 : List (List ℕ) := [[10,6,4,4,2],[10,6,5,1,1,1,1,1],[10,6,5,2,1,1,1],[10,6,5,2,2,1],[10,6,5,3,1,1],[10,6,5,3,2],[10,6,5,4,1],[10,6,5,5]]
theorem norm209 : (rows209.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos209 : (rows209.map (finiteEnergyTerm 26 X true)).sum = (42009527200688087040000000 : ℤ) := by decide +kernel
theorem neg209 : (rows209.map (finiteEnergyTerm 26 X false)).sum = (42009527200688087040000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
