import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows260 : List (List ℕ) := [[13,3,3,3,1,1,1,1],[13,3,3,3,2,1,1],[13,3,3,3,2,2],[13,3,3,3,3,1],[13,4,1,1,1,1,1,1,1,1,1],[13,4,2,1,1,1,1,1,1,1],[13,4,2,2,1,1,1,1,1],[13,4,2,2,2,1,1,1]]
theorem norm260 : (rows260.map (sourceTerm 26 X)).sum = (574489260864110592000000 : ℤ) := by decide +kernel
theorem pos260 : (rows260.map (finiteEnergyTerm 26 X true)).sum = (454995494604375588864000000 : ℤ) := by decide +kernel
theorem neg260 : (rows260.map (finiteEnergyTerm 26 X false)).sum = (462655351415897063424000000 : ℤ) := by decide +kernel
def rows261 : List (List ℕ) := [[13,4,2,2,2,2,1],[13,4,3,1,1,1,1,1,1],[13,4,3,2,1,1,1,1],[13,4,3,2,2,1,1],[13,4,3,2,2,2],[13,4,3,3,1,1,1],[13,4,3,3,2,1],[13,4,3,3,3]]
theorem norm261 : (rows261.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos261 : (rows261.map (finiteEnergyTerm 26 X true)).sum = (538143240293441195212800000 : ℤ) := by decide +kernel
theorem neg261 : (rows261.map (finiteEnergyTerm 26 X false)).sum = (538143240293441195212800000 : ℤ) := by decide +kernel
def rows262 : List (List ℕ) := [[13,4,4,1,1,1,1,1],[13,4,4,2,1,1,1],[13,4,4,2,2,1],[13,4,4,3,1,1],[13,4,4,3,2],[13,4,4,4,1],[13,5,1,1,1,1,1,1,1,1],[13,5,2,1,1,1,1,1,1]]
theorem norm262 : (rows262.map (sourceTerm 26 X)).sum = (482570979125852897280000 : ℤ) := by decide +kernel
theorem pos262 : (rows262.map (finiteEnergyTerm 26 X true)).sum = (2582375186725046239887360000 : ℤ) := by decide +kernel
theorem neg262 : (rows262.map (finiteEnergyTerm 26 X false)).sum = (2474279287400855190896640000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
