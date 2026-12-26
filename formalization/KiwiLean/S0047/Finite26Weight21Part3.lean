import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows219 : List (List ℕ) := [[10,10,2,2,1,1],[10,10,2,2,2],[10,10,3,1,1,1],[10,10,3,2,1],[10,10,3,3],[10,10,4,1,1],[10,10,4,2],[10,10,5,1]]
theorem norm219 : (rows219.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos219 : (rows219.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg219 : (rows219.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
