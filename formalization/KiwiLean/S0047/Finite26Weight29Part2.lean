import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows296 : List (List ℕ) := [[17,9],[18,1,1,1,1,1,1,1,1],[18,2,1,1,1,1,1,1],[18,2,2,1,1,1,1],[18,2,2,2,1,1],[18,2,2,2,2],[18,3,1,1,1,1,1],[18,3,2,1,1,1]]
theorem norm296 : (rows296.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos296 : (rows296.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg296 : (rows296.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows297 : List (List ℕ) := [[18,3,2,2,1],[18,3,3,1,1],[18,3,3,2],[18,4,1,1,1,1],[18,4,2,1,1],[18,4,2,2],[18,4,3,1],[18,4,4]]
theorem norm297 : (rows297.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos297 : (rows297.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg297 : (rows297.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows298 : List (List ℕ) := [[18,5,1,1,1],[18,5,2,1],[18,5,3],[18,6,1,1],[18,6,2],[18,7,1],[18,8],[19,1,1,1,1,1,1,1]]
theorem norm298 : (rows298.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos298 : (rows298.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg298 : (rows298.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
