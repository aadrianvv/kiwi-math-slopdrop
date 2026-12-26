import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows233 : List (List ℕ) := [[11,6,5,2,1,1],[11,6,5,2,2],[11,6,5,3,1],[11,6,5,4],[11,6,6,1,1,1],[11,6,6,2,1],[11,6,6,3],[11,7,1,1,1,1,1,1,1,1]]
theorem norm233 : (rows233.map (sourceTerm 26 X)).sum = (407365112249096601600000 : ℤ) := by decide +kernel
theorem pos233 : (rows233.map (finiteEnergyTerm 26 X true)).sum = (1246944608594484697497600000 : ℤ) := by decide +kernel
theorem neg233 : (rows233.map (finiteEnergyTerm 26 X false)).sum = (1338194393738282336256000000 : ℤ) := by decide +kernel
def rows234 : List (List ℕ) := [[11,7,2,1,1,1,1,1,1],[11,7,2,2,1,1,1,1],[11,7,2,2,2,1,1],[11,7,2,2,2,2],[11,7,3,1,1,1,1,1],[11,7,3,2,1,1,1],[11,7,3,2,2,1],[11,7,3,3,1,1]]
theorem norm234 : (rows234.map (sourceTerm 26 X)).sum = (4131846138526551244800000 : ℤ) := by decide +kernel
theorem pos234 : (rows234.map (finiteEnergyTerm 26 X true)).sum = (187213366586477681049600000 : ℤ) := by decide +kernel
theorem neg234 : (rows234.map (finiteEnergyTerm 26 X false)).sum = (785923691560578514944000000 : ℤ) := by decide +kernel
def rows235 : List (List ℕ) := [[11,7,3,3,2],[11,7,4,1,1,1,1],[11,7,4,2,1,1],[11,7,4,2,2],[11,7,4,3,1],[11,7,4,4],[11,7,5,1,1,1],[11,7,5,2,1]]
theorem norm235 : (rows235.map (sourceTerm 26 X)).sum = (2793360769708090982400000 : ℤ) := by decide +kernel
theorem pos235 : (rows235.map (finiteEnergyTerm 26 X true)).sum = (125934014701006435123200000 : ℤ) := by decide +kernel
theorem neg235 : (rows235.map (finiteEnergyTerm 26 X false)).sum = (81240242385676979404800000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
