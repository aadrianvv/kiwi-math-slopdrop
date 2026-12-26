import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows249 : List (List ℕ) := [[12,5,4,3,1,1],[12,5,4,3,2],[12,5,4,4,1],[12,5,5,1,1,1,1],[12,5,5,2,1,1],[12,5,5,2,2],[12,5,5,3,1],[12,5,5,4]]
theorem norm249 : (rows249.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos249 : (rows249.map (finiteEnergyTerm 26 X true)).sum = (71472208944103998750720000 : ℤ) := by decide +kernel
theorem neg249 : (rows249.map (finiteEnergyTerm 26 X false)).sum = (71472208944103998750720000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
