import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows180 : List (List ℕ) := [[9,6,4,4,1,1,1],[9,6,4,4,2,1],[9,6,4,4,3],[9,6,5,1,1,1,1,1,1],[9,6,5,2,1,1,1,1],[9,6,5,2,2,1,1],[9,6,5,2,2,2],[9,6,5,3,1,1,1]]
theorem norm180 : (rows180.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos180 : (rows180.map (finiteEnergyTerm 26 X true)).sum = (100822865281651408896000000 : ℤ) := by decide +kernel
theorem neg180 : (rows180.map (finiteEnergyTerm 26 X false)).sum = (100822865281651408896000000 : ℤ) := by decide +kernel
def rows181 : List (List ℕ) := [[9,6,5,3,2,1],[9,6,5,3,3],[9,6,5,4,1,1],[9,6,5,4,2],[9,6,5,5,1],[9,6,6,1,1,1,1,1],[9,6,6,2,1,1,1],[9,6,6,2,2,1]]
theorem norm181 : (rows181.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos181 : (rows181.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg181 : (rows181.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows182 : List (List ℕ) := [[9,6,6,3,1,1],[9,6,6,3,2],[9,6,6,4,1],[9,6,6,5],[9,7,1,1,1,1,1,1,1,1,1,1],[9,7,2,1,1,1,1,1,1,1,1],[9,7,2,2,1,1,1,1,1,1],[9,7,2,2,2,1,1,1,1]]
theorem norm182 : (rows182.map (sourceTerm 26 X)).sum = (1039918379306526720000000 : ℤ) := by decide +kernel
theorem pos182 : (rows182.map (finiteEnergyTerm 26 X true)).sum = (2257099181589501849600000000 : ℤ) := by decide +kernel
theorem neg182 : (rows182.map (finiteEnergyTerm 26 X false)).sum = (1633148154005585817600000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
