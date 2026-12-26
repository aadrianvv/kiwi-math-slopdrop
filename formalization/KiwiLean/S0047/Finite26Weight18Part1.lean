import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows183 : List (List ℕ) := [[9,7,2,2,2,2,1,1],[9,7,2,2,2,2,2],[9,7,3,1,1,1,1,1,1,1],[9,7,3,2,1,1,1,1,1],[9,7,3,2,2,1,1,1],[9,7,3,2,2,2,1],[9,7,3,3,1,1,1,1],[9,7,3,3,2,1,1]]
theorem norm183 : (rows183.map (sourceTerm 26 X)).sum = (2281469787883173888000000 : ℤ) := by decide +kernel
theorem pos183 : (rows183.map (finiteEnergyTerm 26 X true)).sum = (933706990392254926848000000 : ℤ) := by decide +kernel
theorem neg183 : (rows183.map (finiteEnergyTerm 26 X false)).sum = (515897951158200619008000000 : ℤ) := by decide +kernel
def rows184 : List (List ℕ) := [[9,7,3,3,2,2],[9,7,3,3,3,1],[9,7,4,1,1,1,1,1,1],[9,7,4,2,1,1,1,1],[9,7,4,2,2,1,1],[9,7,4,2,2,2],[9,7,4,3,1,1,1],[9,7,4,3,2,1]]
theorem norm184 : (rows184.map (sourceTerm 26 X)).sum = (3823089247893307392000000 : ℤ) := by decide +kernel
theorem pos184 : (rows184.map (finiteEnergyTerm 26 X true)).sum = (375374018711756832768000000 : ℤ) := by decide +kernel
theorem neg184 : (rows184.map (finiteEnergyTerm 26 X false)).sum = (155590841484029952000000000 : ℤ) := by decide +kernel
def rows185 : List (List ℕ) := [[9,7,4,3,3],[9,7,4,4,1,1],[9,7,4,4,2],[9,7,5,1,1,1,1,1],[9,7,5,2,1,1,1],[9,7,5,2,2,1],[9,7,5,3,1,1],[9,7,5,3,2]]
theorem norm185 : (rows185.map (sourceTerm 26 X)).sum = (400090735244648448000000 : ℤ) := by decide +kernel
theorem pos185 : (rows185.map (finiteEnergyTerm 26 X true)).sum = (13603084998318047232000000 : ℤ) := by decide +kernel
theorem neg185 : (rows185.map (finiteEnergyTerm 26 X false)).sum = (4000907352446484480000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
