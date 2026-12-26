import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows289 : List (List ℕ) := [[16,4,2,1,1,1,1],[16,4,2,2,1,1],[16,4,2,2,2],[16,4,3,1,1,1],[16,4,3,2,1],[16,4,3,3],[16,4,4,1,1],[16,4,4,2]]
theorem norm289 : (rows289.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos289 : (rows289.map (finiteEnergyTerm 26 X true)).sum = (2800635146712539136000000000 : ℤ) := by decide +kernel
theorem neg289 : (rows289.map (finiteEnergyTerm 26 X false)).sum = (2800635146712539136000000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
