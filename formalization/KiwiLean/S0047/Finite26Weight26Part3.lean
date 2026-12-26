import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows269 : List (List ℕ) := [[13,9,1,1,1,1],[13,9,2,1,1],[13,9,2,2],[13,9,3,1],[13,9,4],[13,10,1,1,1],[13,10,2,1],[13,10,3]]
theorem norm269 : (rows269.map (sourceTerm 26 X)).sum = (3446935565184663552000000 : ℤ) := by decide +kernel
theorem pos269 : (rows269.map (finiteEnergyTerm 26 X true)).sum = (64802388625471674777600000 : ℤ) := by decide +kernel
theorem neg269 : (rows269.map (finiteEnergyTerm 26 X false)).sum = (51014646364733020569600000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
