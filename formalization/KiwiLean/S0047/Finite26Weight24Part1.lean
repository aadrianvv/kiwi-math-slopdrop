import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows243 : List (List ℕ) := [[12,3,3,1,1,1,1,1,1,1,1],[12,3,3,2,1,1,1,1,1,1],[12,3,3,2,2,1,1,1,1],[12,3,3,2,2,2,1,1],[12,3,3,2,2,2,2],[12,3,3,3,1,1,1,1,1],[12,3,3,3,2,1,1,1],[12,3,3,3,2,2,1]]
theorem norm243 : (rows243.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos243 : (rows243.map (finiteEnergyTerm 26 X true)).sum = (4585039825903671214080000000 : ℤ) := by decide +kernel
theorem neg243 : (rows243.map (finiteEnergyTerm 26 X false)).sum = (4585039825903671214080000000 : ℤ) := by decide +kernel
def rows244 : List (List ℕ) := [[12,3,3,3,3,1,1],[12,3,3,3,3,2],[12,4,1,1,1,1,1,1,1,1,1,1],[12,4,2,1,1,1,1,1,1,1,1],[12,4,2,2,1,1,1,1,1,1],[12,4,2,2,2,1,1,1,1],[12,4,2,2,2,2,1,1],[12,4,2,2,2,2,2]]
theorem norm244 : (rows244.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos244 : (rows244.map (finiteEnergyTerm 26 X true)).sum = (29178329256062835165757440000 : ℤ) := by decide +kernel
theorem neg244 : (rows244.map (finiteEnergyTerm 26 X false)).sum = (29178329256062835165757440000 : ℤ) := by decide +kernel
def rows245 : List (List ℕ) := [[12,4,3,1,1,1,1,1,1,1],[12,4,3,2,1,1,1,1,1],[12,4,3,2,2,1,1,1],[12,4,3,2,2,2,1],[12,4,3,3,1,1,1,1],[12,4,3,3,2,1,1],[12,4,3,3,2,2],[12,4,3,3,3,1]]
theorem norm245 : (rows245.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos245 : (rows245.map (finiteEnergyTerm 26 X true)).sum = (186282246329908317388800000 : ℤ) := by decide +kernel
theorem neg245 : (rows245.map (finiteEnergyTerm 26 X false)).sum = (186282246329908317388800000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
