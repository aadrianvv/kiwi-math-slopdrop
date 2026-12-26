import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows189 : List (List ℕ) := [[9,8,4,2,2,1],[9,8,4,3,1,1],[9,8,4,3,2],[9,8,4,4,1],[9,8,5,1,1,1,1],[9,8,5,2,1,1],[9,8,5,2,2],[9,8,5,3,1]]
theorem norm189 : (rows189.map (sourceTerm 26 X)).sum = (1633703835582314496000000 : ℤ) := by decide +kernel
theorem pos189 : (rows189.map (finiteEnergyTerm 26 X true)).sum = (92887732365965881344000000 : ℤ) := by decide +kernel
theorem neg189 : (rows189.map (finiteEnergyTerm 26 X false)).sum = (72349741290073927680000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
