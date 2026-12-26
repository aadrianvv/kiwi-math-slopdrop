import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows293 : List (List ℕ) := [[17,3,1,1,1,1,1,1],[17,3,2,1,1,1,1],[17,3,2,2,1,1],[17,3,2,2,2],[17,3,3,1,1,1],[17,3,3,2,1],[17,3,3,3],[17,4,1,1,1,1,1]]
theorem norm293 : (rows293.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos293 : (rows293.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg293 : (rows293.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows294 : List (List ℕ) := [[17,4,2,1,1,1],[17,4,2,2,1],[17,4,3,1,1],[17,4,3,2],[17,4,4,1],[17,5,1,1,1,1],[17,5,2,1,1],[17,5,2,2]]
theorem norm294 : (rows294.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos294 : (rows294.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg294 : (rows294.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows295 : List (List ℕ) := [[17,5,3,1],[17,5,4],[17,6,1,1,1],[17,6,2,1],[17,6,3],[17,7,1,1],[17,7,2],[17,8,1]]
theorem norm295 : (rows295.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos295 : (rows295.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg295 : (rows295.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
