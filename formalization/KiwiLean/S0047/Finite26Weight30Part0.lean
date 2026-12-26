import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows300 : List (List ℕ) := [[19,4,2,1],[19,4,3],[19,5,1,1],[19,5,2],[19,6,1],[19,7],[20,1,1,1,1,1,1],[20,2,1,1,1,1]]
theorem norm300 : (rows300.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos300 : (rows300.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg300 : (rows300.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows301 : List (List ℕ) := [[20,2,2,1,1],[20,2,2,2],[20,3,1,1,1],[20,3,2,1],[20,3,3],[20,4,1,1],[20,4,2],[20,5,1]]
theorem norm301 : (rows301.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos301 : (rows301.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg301 : (rows301.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows302 : List (List ℕ) := [[20,6],[21,1,1,1,1,1],[21,2,1,1,1],[21,2,2,1],[21,3,1,1],[21,3,2],[21,4,1],[21,5]]
theorem norm302 : (rows302.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos302 : (rows302.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg302 : (rows302.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
