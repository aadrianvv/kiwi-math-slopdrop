import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows200 : List (List ℕ) := [[10,4,4,2,2,1,1,1,1],[10,4,4,2,2,2,1,1],[10,4,4,2,2,2,2],[10,4,4,3,1,1,1,1,1],[10,4,4,3,2,1,1,1],[10,4,4,3,2,2,1],[10,4,4,3,3,1,1],[10,4,4,3,3,2]]
theorem norm200 : (rows200.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos200 : (rows200.map (finiteEnergyTerm 26 X true)).sum = (22237830743532573641472000000 : ℤ) := by decide +kernel
theorem neg200 : (rows200.map (finiteEnergyTerm 26 X false)).sum = (22237830743532573641472000000 : ℤ) := by decide +kernel
def rows201 : List (List ℕ) := [[10,4,4,4,1,1,1,1],[10,4,4,4,2,1,1],[10,4,4,4,2,2],[10,4,4,4,3,1],[10,4,4,4,4],[10,5,1,1,1,1,1,1,1,1,1,1,1],[10,5,2,1,1,1,1,1,1,1,1,1],[10,5,2,2,1,1,1,1,1,1,1]]
theorem norm201 : (rows201.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos201 : (rows201.map (finiteEnergyTerm 26 X true)).sum = (622266121660192289280000000 : ℤ) := by decide +kernel
theorem neg201 : (rows201.map (finiteEnergyTerm 26 X false)).sum = (622266121660192289280000000 : ℤ) := by decide +kernel
def rows202 : List (List ℕ) := [[10,5,2,2,2,1,1,1,1,1],[10,5,2,2,2,2,1,1,1],[10,5,2,2,2,2,2,1],[10,5,3,1,1,1,1,1,1,1,1],[10,5,3,2,1,1,1,1,1,1],[10,5,3,2,2,1,1,1,1],[10,5,3,2,2,2,1,1],[10,5,3,2,2,2,2]]
theorem norm202 : (rows202.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos202 : (rows202.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg202 : (rows202.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
