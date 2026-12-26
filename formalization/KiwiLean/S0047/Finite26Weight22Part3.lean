import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows229 : List (List ℕ) := [[11,5,4,2,2,2],[11,5,4,3,1,1,1],[11,5,4,3,2,1],[11,5,4,3,3],[11,5,4,4,1,1],[11,5,4,4,2],[11,5,5,1,1,1,1,1],[11,5,5,2,1,1,1]]
theorem norm229 : (rows229.map (sourceTerm 26 X)).sum = (3055238341868224512000000 : ℤ) := by decide +kernel
theorem pos229 : (rows229.map (finiteEnergyTerm 26 X true)).sum = (10846096113632197017600000 : ℤ) := by decide +kernel
theorem neg229 : (rows229.map (finiteEnergyTerm 26 X false)).sum = (216158112687176884224000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
