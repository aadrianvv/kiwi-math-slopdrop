import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows279 : List (List ℕ) := [[14,8,3,1],[14,8,4],[14,9,1,1,1],[14,9,2,1],[14,9,3],[14,10,1,1],[14,10,2],[14,11,1]]
theorem norm279 : (rows279.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos279 : (rows279.map (finiteEnergyTerm 26 X true)).sum = (115226131750458753024000000 : ℤ) := by decide +kernel
theorem neg279 : (rows279.map (finiteEnergyTerm 26 X false)).sum = (115226131750458753024000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
