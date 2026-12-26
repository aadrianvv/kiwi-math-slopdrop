import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows216 : List (List ℕ) := [[10,8,5,1,1,1],[10,8,5,2,1],[10,8,5,3],[10,8,6,1,1],[10,8,6,2],[10,8,7,1],[10,8,8],[10,9,1,1,1,1,1,1,1]]
theorem norm216 : (rows216.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos216 : (rows216.map (finiteEnergyTerm 26 X true)).sum = (58813338080963321856000000 : ℤ) := by decide +kernel
theorem neg216 : (rows216.map (finiteEnergyTerm 26 X false)).sum = (58813338080963321856000000 : ℤ) := by decide +kernel
def rows217 : List (List ℕ) := [[10,9,2,1,1,1,1,1],[10,9,2,2,1,1,1],[10,9,2,2,2,1],[10,9,3,1,1,1,1],[10,9,3,2,1,1],[10,9,3,2,2],[10,9,3,3,1],[10,9,4,1,1,1]]
theorem norm217 : (rows217.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos217 : (rows217.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg217 : (rows217.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows218 : List (List ℕ) := [[10,9,4,2,1],[10,9,4,3],[10,9,5,1,1],[10,9,5,2],[10,9,6,1],[10,9,7],[10,10,1,1,1,1,1,1],[10,10,2,1,1,1,1]]
theorem norm218 : (rows218.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos218 : (rows218.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg218 : (rows218.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
