import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows210 : List (List ℕ) := [[10,6,6,1,1,1,1],[10,6,6,2,1,1],[10,6,6,2,2],[10,6,6,3,1],[10,6,6,4],[10,7,1,1,1,1,1,1,1,1,1],[10,7,2,1,1,1,1,1,1,1],[10,7,2,2,1,1,1,1,1]]
theorem norm210 : (rows210.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos210 : (rows210.map (finiteEnergyTerm 26 X true)).sum = (887241214478532398284800000 : ℤ) := by decide +kernel
theorem neg210 : (rows210.map (finiteEnergyTerm 26 X false)).sum = (887241214478532398284800000 : ℤ) := by decide +kernel
def rows211 : List (List ℕ) := [[10,7,2,2,2,1,1,1],[10,7,2,2,2,2,1],[10,7,3,1,1,1,1,1,1],[10,7,3,2,1,1,1,1],[10,7,3,2,2,1,1],[10,7,3,2,2,2],[10,7,3,3,1,1,1],[10,7,3,3,2,1]]
theorem norm211 : (rows211.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos211 : (rows211.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg211 : (rows211.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows212 : List (List ℕ) := [[10,7,3,3,3],[10,7,4,1,1,1,1,1],[10,7,4,2,1,1,1],[10,7,4,2,2,1],[10,7,4,3,1,1],[10,7,4,3,2],[10,7,4,4,1],[10,7,5,1,1,1,1]]
theorem norm212 : (rows212.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos212 : (rows212.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg212 : (rows212.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
