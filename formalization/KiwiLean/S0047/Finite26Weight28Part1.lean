import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows283 : List (List ℕ) := [[15,4,3,3,1],[15,4,4,1,1,1],[15,4,4,2,1],[15,4,4,3],[15,5,1,1,1,1,1,1],[15,5,2,1,1,1,1],[15,5,2,2,1,1],[15,5,2,2,2]]
theorem norm283 : (rows283.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos283 : (rows283.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg283 : (rows283.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows284 : List (List ℕ) := [[15,5,3,1,1,1],[15,5,3,2,1],[15,5,3,3],[15,5,4,1,1],[15,5,4,2],[15,5,5,1],[15,6,1,1,1,1,1],[15,6,2,1,1,1]]
theorem norm284 : (rows284.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos284 : (rows284.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg284 : (rows284.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows285 : List (List ℕ) := [[15,6,2,2,1],[15,6,3,1,1],[15,6,3,2],[15,6,4,1],[15,6,5],[15,7,1,1,1,1],[15,7,2,1,1],[15,7,2,2]]
theorem norm285 : (rows285.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos285 : (rows285.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg285 : (rows285.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
