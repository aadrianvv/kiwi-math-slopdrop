import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows203 : List (List ℕ) := [[10,5,3,3,1,1,1,1,1],[10,5,3,3,2,1,1,1],[10,5,3,3,2,2,1],[10,5,3,3,3,1,1],[10,5,3,3,3,2],[10,5,4,1,1,1,1,1,1,1],[10,5,4,2,1,1,1,1,1],[10,5,4,2,2,1,1,1]]
theorem norm203 : (rows203.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos203 : (rows203.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg203 : (rows203.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows204 : List (List ℕ) := [[10,5,4,2,2,2,1],[10,5,4,3,1,1,1,1],[10,5,4,3,2,1,1],[10,5,4,3,2,2],[10,5,4,3,3,1],[10,5,4,4,1,1,1],[10,5,4,4,2,1],[10,5,4,4,3]]
theorem norm204 : (rows204.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos204 : (rows204.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg204 : (rows204.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows205 : List (List ℕ) := [[10,5,5,1,1,1,1,1,1],[10,5,5,2,1,1,1,1],[10,5,5,2,2,1,1],[10,5,5,2,2,2],[10,5,5,3,1,1,1],[10,5,5,3,2,1],[10,5,5,3,3],[10,5,5,4,1,1]]
theorem norm205 : (rows205.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos205 : (rows205.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg205 : (rows205.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
