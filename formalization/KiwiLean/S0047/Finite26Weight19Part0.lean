import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows190 : List (List ℕ) := [[9,8,5,4],[9,8,6,1,1,1],[9,8,6,2,1],[9,8,6,3],[9,8,7,1,1],[9,8,7,2],[9,8,8,1],[9,9,1,1,1,1,1,1,1,1]]
theorem norm190 : (rows190.map (sourceTerm 26 X)).sum = (3000680514334863360000000 : ℤ) := by decide +kernel
theorem pos190 : (rows190.map (finiteEnergyTerm 26 X true)).sum = (49411205802714083328000000 : ℤ) := by decide +kernel
theorem neg190 : (rows190.map (finiteEnergyTerm 26 X false)).sum = (95821731091093303296000000 : ℤ) := by decide +kernel
def rows191 : List (List ℕ) := [[9,9,2,1,1,1,1,1,1],[9,9,2,2,1,1,1,1],[9,9,2,2,2,1,1],[9,9,2,2,2,2],[9,9,3,1,1,1,1,1],[9,9,3,2,1,1,1],[9,9,3,2,2,1],[9,9,3,3,1,1]]
theorem norm191 : (rows191.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos191 : (rows191.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg191 : (rows191.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows192 : List (List ℕ) := [[9,9,3,3,2],[9,9,4,1,1,1,1],[9,9,4,2,1,1],[9,9,4,2,2],[9,9,4,3,1],[9,9,4,4],[9,9,5,1,1,1],[9,9,5,2,1]]
theorem norm192 : (rows192.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos192 : (rows192.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg192 : (rows192.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
