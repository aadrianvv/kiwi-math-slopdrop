import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows303 : List (List ℕ) := [[22,1,1,1,1],[22,2,1,1],[22,2,2],[22,3,1],[22,4],[23,1,1,1],[23,2,1],[23,3]]
theorem norm303 : (rows303.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos303 : (rows303.map (finiteEnergyTerm 26 X true)).sum = (219977160614512164864000000 : ℤ) := by decide +kernel
theorem neg303 : (rows303.map (finiteEnergyTerm 26 X false)).sum = (219977160614512164864000000 : ℤ) := by decide +kernel
def rows304 : List (List ℕ) := [[24,1,1],[24,2],[25,1],[26]]
theorem norm304 : (rows304.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos304 : (rows304.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg304 : (rows304.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
