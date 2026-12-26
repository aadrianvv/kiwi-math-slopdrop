import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows270 : List (List ℕ) := [[13,11,1,1],[13,11,2],[13,12,1],[13,13],[14,1,1,1,1,1,1,1,1,1,1,1,1],[14,2,1,1,1,1,1,1,1,1,1,1],[14,2,2,1,1,1,1,1,1,1,1],[14,2,2,2,1,1,1,1,1,1]]
theorem norm270 : (rows270.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos270 : (rows270.map (finiteEnergyTerm 26 X true)).sum = (219823895293950269177856000000 : ℤ) := by decide +kernel
theorem neg270 : (rows270.map (finiteEnergyTerm 26 X false)).sum = (219823895293950269177856000000 : ℤ) := by decide +kernel
def rows271 : List (List ℕ) := [[14,2,2,2,2,1,1,1,1],[14,2,2,2,2,2,1,1],[14,2,2,2,2,2,2],[14,3,1,1,1,1,1,1,1,1,1],[14,3,2,1,1,1,1,1,1,1],[14,3,2,2,1,1,1,1,1],[14,3,2,2,2,1,1,1],[14,3,2,2,2,2,1]]
theorem norm271 : (rows271.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos271 : (rows271.map (finiteEnergyTerm 26 X true)).sum = (1780462303631434347724800000000 : ℤ) := by decide +kernel
theorem neg271 : (rows271.map (finiteEnergyTerm 26 X false)).sum = (1780462303631434347724800000000 : ℤ) := by decide +kernel
def rows272 : List (List ℕ) := [[14,3,3,1,1,1,1,1,1],[14,3,3,2,1,1,1,1],[14,3,3,2,2,1,1],[14,3,3,2,2,2],[14,3,3,3,1,1,1],[14,3,3,3,2,1],[14,3,3,3,3],[14,4,1,1,1,1,1,1,1,1]]
theorem norm272 : (rows272.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos272 : (rows272.map (finiteEnergyTerm 26 X true)).sum = (89398052064109780992000000 : ℤ) := by decide +kernel
theorem neg272 : (rows272.map (finiteEnergyTerm 26 X false)).sum = (89398052064109780992000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
