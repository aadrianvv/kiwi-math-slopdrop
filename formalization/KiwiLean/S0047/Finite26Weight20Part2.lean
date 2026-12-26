import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows206 : List (List ℕ) := [[10,5,5,4,2],[10,5,5,5,1],[10,6,1,1,1,1,1,1,1,1,1,1],[10,6,2,1,1,1,1,1,1,1,1],[10,6,2,2,1,1,1,1,1,1],[10,6,2,2,2,1,1,1,1],[10,6,2,2,2,2,1,1],[10,6,2,2,2,2,2]]
theorem norm206 : (rows206.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos206 : (rows206.map (finiteEnergyTerm 26 X true)).sum = (77568258113448292270080000000 : ℤ) := by decide +kernel
theorem neg206 : (rows206.map (finiteEnergyTerm 26 X false)).sum = (77568258113448292270080000000 : ℤ) := by decide +kernel
def rows207 : List (List ℕ) := [[10,6,3,1,1,1,1,1,1,1],[10,6,3,2,1,1,1,1,1],[10,6,3,2,2,1,1,1],[10,6,3,2,2,2,1],[10,6,3,3,1,1,1,1],[10,6,3,3,2,1,1],[10,6,3,3,2,2],[10,6,3,3,3,1]]
theorem norm207 : (rows207.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos207 : (rows207.map (finiteEnergyTerm 26 X true)).sum = (18431913445564124233728000000 : ℤ) := by decide +kernel
theorem neg207 : (rows207.map (finiteEnergyTerm 26 X false)).sum = (18431913445564124233728000000 : ℤ) := by decide +kernel
def rows208 : List (List ℕ) := [[10,6,4,1,1,1,1,1,1],[10,6,4,2,1,1,1,1],[10,6,4,2,2,1,1],[10,6,4,2,2,2],[10,6,4,3,1,1,1],[10,6,4,3,2,1],[10,6,4,3,3],[10,6,4,4,1,1]]
theorem norm208 : (rows208.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos208 : (rows208.map (finiteEnergyTerm 26 X true)).sum = (788098730284908512870400000 : ℤ) := by decide +kernel
theorem neg208 : (rows208.map (finiteEnergyTerm 26 X false)).sum = (788098730284908512870400000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
