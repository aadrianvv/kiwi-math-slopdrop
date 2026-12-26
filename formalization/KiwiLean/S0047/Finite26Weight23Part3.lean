import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows239 : List (List ℕ) := [[11,9,3,2,1],[11,9,3,3],[11,9,4,1,1],[11,9,4,2],[11,9,5,1],[11,9,6],[11,10,1,1,1,1,1],[11,10,2,1,1,1]]
theorem norm239 : (rows239.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos239 : (rows239.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg239 : (rows239.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
