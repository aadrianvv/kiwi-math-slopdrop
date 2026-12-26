import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows193 : List (List ℕ) := [[9,9,5,3],[9,9,6,1,1],[9,9,6,2],[9,9,7,1],[9,9,8],[10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm193 : (rows193.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos193 : (rows193.map (finiteEnergyTerm 26 X true)).sum = (7031880861294441952800000000 : ℤ) := by decide +kernel
theorem neg193 : (rows193.map (finiteEnergyTerm 26 X false)).sum = (7031880861294441952800000000 : ℤ) := by decide +kernel
def rows194 : List (List ℕ) := [[10,2,2,2,1,1,1,1,1,1,1,1,1,1],[10,2,2,2,2,1,1,1,1,1,1,1,1],[10,2,2,2,2,2,1,1,1,1,1,1],[10,2,2,2,2,2,2,1,1,1,1],[10,2,2,2,2,2,2,2,1,1],[10,2,2,2,2,2,2,2,2],[10,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,3,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm194 : (rows194.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos194 : (rows194.map (finiteEnergyTerm 26 X true)).sum = (58212336359977473954440160000000 : ℤ) := by decide +kernel
theorem neg194 : (rows194.map (finiteEnergyTerm 26 X false)).sum = (58212336359977473954440160000000 : ℤ) := by decide +kernel
def rows195 : List (List ℕ) := [[10,3,2,2,1,1,1,1,1,1,1,1,1],[10,3,2,2,2,1,1,1,1,1,1,1],[10,3,2,2,2,2,1,1,1,1,1],[10,3,2,2,2,2,2,1,1,1],[10,3,2,2,2,2,2,2,1],[10,3,3,1,1,1,1,1,1,1,1,1,1],[10,3,3,2,1,1,1,1,1,1,1,1],[10,3,3,2,2,1,1,1,1,1,1]]
theorem norm195 : (rows195.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos195 : (rows195.map (finiteEnergyTerm 26 X true)).sum = (2621076314052101790044160000000 : ℤ) := by decide +kernel
theorem neg195 : (rows195.map (finiteEnergyTerm 26 X false)).sum = (2621076314052101790044160000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
