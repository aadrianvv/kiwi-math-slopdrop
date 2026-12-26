import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows280 : List (List ℕ) := [[14,12],[15,1,1,1,1,1,1,1,1,1,1,1],[15,2,1,1,1,1,1,1,1,1,1],[15,2,2,1,1,1,1,1,1,1],[15,2,2,2,1,1,1,1,1],[15,2,2,2,2,1,1,1],[15,2,2,2,2,2,1],[15,3,1,1,1,1,1,1,1,1]]
theorem norm280 : (rows280.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos280 : (rows280.map (finiteEnergyTerm 26 X true)).sum = (38408710583486251008000000 : ℤ) := by decide +kernel
theorem neg280 : (rows280.map (finiteEnergyTerm 26 X false)).sum = (38408710583486251008000000 : ℤ) := by decide +kernel
def rows281 : List (List ℕ) := [[15,3,2,1,1,1,1,1,1],[15,3,2,2,1,1,1,1],[15,3,2,2,2,1,1],[15,3,2,2,2,2],[15,3,3,1,1,1,1,1],[15,3,3,2,1,1,1],[15,3,3,2,2,1],[15,3,3,3,1,1]]
theorem norm281 : (rows281.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos281 : (rows281.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg281 : (rows281.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows282 : List (List ℕ) := [[15,3,3,3,2],[15,4,1,1,1,1,1,1,1],[15,4,2,1,1,1,1,1],[15,4,2,2,1,1,1],[15,4,2,2,2,1],[15,4,3,1,1,1,1],[15,4,3,2,1,1],[15,4,3,2,2]]
theorem norm282 : (rows282.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos282 : (rows282.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg282 : (rows282.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
