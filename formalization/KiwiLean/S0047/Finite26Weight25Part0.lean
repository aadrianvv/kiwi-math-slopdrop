import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows250 : List (List ℕ) := [[12,6,1,1,1,1,1,1,1,1],[12,6,2,1,1,1,1,1,1],[12,6,2,2,1,1,1,1],[12,6,2,2,2,1,1],[12,6,2,2,2,2],[12,6,3,1,1,1,1,1],[12,6,3,2,1,1,1],[12,6,3,2,2,1]]
theorem norm250 : (rows250.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos250 : (rows250.map (finiteEnergyTerm 26 X true)).sum = (13755119477711013642240000000 : ℤ) := by decide +kernel
theorem neg250 : (rows250.map (finiteEnergyTerm 26 X false)).sum = (13755119477711013642240000000 : ℤ) := by decide +kernel
def rows251 : List (List ℕ) := [[12,6,3,3,1,1],[12,6,3,3,2],[12,6,4,1,1,1,1],[12,6,4,2,1,1],[12,6,4,2,2],[12,6,4,3,1],[12,6,4,4],[12,6,5,1,1,1]]
theorem norm251 : (rows251.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos251 : (rows251.map (finiteEnergyTerm 26 X true)).sum = (436899082887156105216000000 : ℤ) := by decide +kernel
theorem neg251 : (rows251.map (finiteEnergyTerm 26 X false)).sum = (436899082887156105216000000 : ℤ) := by decide +kernel
def rows252 : List (List ℕ) := [[12,6,5,2,1],[12,6,5,3],[12,6,6,1,1],[12,6,6,2],[12,7,1,1,1,1,1,1,1],[12,7,2,1,1,1,1,1],[12,7,2,2,1,1,1],[12,7,2,2,2,1]]
theorem norm252 : (rows252.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos252 : (rows252.map (finiteEnergyTerm 26 X true)).sum = (3536040021971750092800000 : ℤ) := by decide +kernel
theorem neg252 : (rows252.map (finiteEnergyTerm 26 X false)).sum = (3536040021971750092800000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
