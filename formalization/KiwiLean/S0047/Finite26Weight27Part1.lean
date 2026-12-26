import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows273 : List (List ℕ) := [[14,4,2,1,1,1,1,1,1],[14,4,2,2,1,1,1,1],[14,4,2,2,2,1,1],[14,4,2,2,2,2],[14,4,3,1,1,1,1,1],[14,4,3,2,1,1,1],[14,4,3,2,2,1],[14,4,3,3,1,1]]
theorem norm273 : (rows273.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos273 : (rows273.map (finiteEnergyTerm 26 X true)).sum = (10895670992917511184384000000 : ℤ) := by decide +kernel
theorem neg273 : (rows273.map (finiteEnergyTerm 26 X false)).sum = (10895670992917511184384000000 : ℤ) := by decide +kernel
def rows274 : List (List ℕ) := [[14,4,3,3,2],[14,4,4,1,1,1,1],[14,4,4,2,1,1],[14,4,4,2,2],[14,4,4,3,1],[14,4,4,4],[14,5,1,1,1,1,1,1,1],[14,5,2,1,1,1,1,1]]
theorem norm274 : (rows274.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos274 : (rows274.map (finiteEnergyTerm 26 X true)).sum = (382486742893883916288000000 : ℤ) := by decide +kernel
theorem neg274 : (rows274.map (finiteEnergyTerm 26 X false)).sum = (382486742893883916288000000 : ℤ) := by decide +kernel
def rows275 : List (List ℕ) := [[14,5,2,2,1,1,1],[14,5,2,2,2,1],[14,5,3,1,1,1,1],[14,5,3,2,1,1],[14,5,3,2,2],[14,5,3,3,1],[14,5,4,1,1,1],[14,5,4,2,1]]
theorem norm275 : (rows275.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos275 : (rows275.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg275 : (rows275.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
