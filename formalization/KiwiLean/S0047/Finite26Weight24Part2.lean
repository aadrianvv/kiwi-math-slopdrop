import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows246 : List (List ℕ) := [[12,4,4,1,1,1,1,1,1],[12,4,4,2,1,1,1,1],[12,4,4,2,2,1,1],[12,4,4,2,2,2],[12,4,4,3,1,1,1],[12,4,4,3,2,1],[12,4,4,3,3],[12,4,4,4,1,1]]
theorem norm246 : (rows246.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos246 : (rows246.map (finiteEnergyTerm 26 X true)).sum = (4254724914885689455411200000 : ℤ) := by decide +kernel
theorem neg246 : (rows246.map (finiteEnergyTerm 26 X false)).sum = (4254724914885689455411200000 : ℤ) := by decide +kernel
def rows247 : List (List ℕ) := [[12,4,4,4,2],[12,5,1,1,1,1,1,1,1,1,1],[12,5,2,1,1,1,1,1,1,1],[12,5,2,2,1,1,1,1,1],[12,5,2,2,2,1,1,1],[12,5,2,2,2,2,1],[12,5,3,1,1,1,1,1,1],[12,5,3,2,1,1,1,1]]
theorem norm247 : (rows247.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos247 : (rows247.map (finiteEnergyTerm 26 X true)).sum = (630575006004385525923840000 : ℤ) := by decide +kernel
theorem neg247 : (rows247.map (finiteEnergyTerm 26 X false)).sum = (630575006004385525923840000 : ℤ) := by decide +kernel
def rows248 : List (List ℕ) := [[12,5,3,2,2,1,1],[12,5,3,2,2,2],[12,5,3,3,1,1,1],[12,5,3,3,2,1],[12,5,3,3,3],[12,5,4,1,1,1,1,1],[12,5,4,2,1,1,1],[12,5,4,2,2,1]]
theorem norm248 : (rows248.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos248 : (rows248.map (finiteEnergyTerm 26 X true)).sum = (527415610828905370091520000 : ℤ) := by decide +kernel
theorem neg248 : (rows248.map (finiteEnergyTerm 26 X false)).sum = (527415610828905370091520000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
