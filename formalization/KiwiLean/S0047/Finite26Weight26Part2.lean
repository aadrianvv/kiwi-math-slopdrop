import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows266 : List (List ℕ) := [[13,6,4,1,1,1],[13,6,4,2,1],[13,6,4,3],[13,6,5,1,1],[13,6,5,2],[13,6,6,1],[13,7,1,1,1,1,1,1],[13,7,2,1,1,1,1]]
theorem norm266 : (rows266.map (sourceTerm 26 X)).sum = (3791629121703129907200000 : ℤ) := by decide +kernel
theorem pos266 : (rows266.map (finiteEnergyTerm 26 X true)).sum = (56874436825546948608000000 : ℤ) := by decide +kernel
theorem neg266 : (rows266.map (finiteEnergyTerm 26 X false)).sum = (26541403851921909350400000 : ℤ) := by decide +kernel
def rows267 : List (List ℕ) := [[13,7,2,2,1,1],[13,7,2,2,2],[13,7,3,1,1,1],[13,7,3,2,1],[13,7,3,3],[13,7,4,1,1],[13,7,4,2],[13,7,5,1]]
theorem norm267 : (rows267.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos267 : (rows267.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg267 : (rows267.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows268 : List (List ℕ) := [[13,7,6],[13,8,1,1,1,1,1],[13,8,2,1,1,1],[13,8,2,2,1],[13,8,3,1,1],[13,8,3,2],[13,8,4,1],[13,8,5]]
theorem norm268 : (rows268.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos268 : (rows268.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg268 : (rows268.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
