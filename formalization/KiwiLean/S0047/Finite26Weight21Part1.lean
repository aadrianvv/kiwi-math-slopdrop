import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows213 : List (List ℕ) := [[10,7,5,2,1,1],[10,7,5,2,2],[10,7,5,3,1],[10,7,5,4],[10,7,6,1,1,1],[10,7,6,2,1],[10,7,6,3],[10,7,7,1,1]]
theorem norm213 : (rows213.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos213 : (rows213.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg213 : (rows213.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows214 : List (List ℕ) := [[10,7,7,2],[10,8,1,1,1,1,1,1,1,1],[10,8,2,1,1,1,1,1,1],[10,8,2,2,1,1,1,1],[10,8,2,2,2,1,1],[10,8,2,2,2,2],[10,8,3,1,1,1,1,1],[10,8,3,2,1,1,1]]
theorem norm214 : (rows214.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos214 : (rows214.map (finiteEnergyTerm 26 X true)).sum = (2118680488488035856384000000 : ℤ) := by decide +kernel
theorem neg214 : (rows214.map (finiteEnergyTerm 26 X false)).sum = (2118680488488035856384000000 : ℤ) := by decide +kernel
def rows215 : List (List ℕ) := [[10,8,3,2,2,1],[10,8,3,3,1,1],[10,8,3,3,2],[10,8,4,1,1,1,1],[10,8,4,2,1,1],[10,8,4,2,2],[10,8,4,3,1],[10,8,4,4]]
theorem norm215 : (rows215.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos215 : (rows215.map (finiteEnergyTerm 26 X true)).sum = (438859527489854882611200000 : ℤ) := by decide +kernel
theorem neg215 : (rows215.map (finiteEnergyTerm 26 X false)).sum = (438859527489854882611200000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
