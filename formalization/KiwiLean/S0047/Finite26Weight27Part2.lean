import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows276 : List (List ℕ) := [[14,5,4,3],[14,5,5,1,1],[14,5,5,2],[14,6,1,1,1,1,1,1],[14,6,2,1,1,1,1],[14,6,2,2,1,1],[14,6,2,2,2],[14,6,3,1,1,1]]
theorem norm276 : (rows276.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos276 : (rows276.map (finiteEnergyTerm 26 X true)).sum = (219783177227726880768000000 : ℤ) := by decide +kernel
theorem neg276 : (rows276.map (finiteEnergyTerm 26 X false)).sum = (219783177227726880768000000 : ℤ) := by decide +kernel
def rows277 : List (List ℕ) := [[14,6,3,2,1],[14,6,3,3],[14,6,4,1,1],[14,6,4,2],[14,6,5,1],[14,6,6],[14,7,1,1,1,1,1],[14,7,2,1,1,1]]
theorem norm277 : (rows277.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos277 : (rows277.map (finiteEnergyTerm 26 X true)).sum = (81085055676248752128000000 : ℤ) := by decide +kernel
theorem neg277 : (rows277.map (finiteEnergyTerm 26 X false)).sum = (81085055676248752128000000 : ℤ) := by decide +kernel
def rows278 : List (List ℕ) := [[14,7,2,2,1],[14,7,3,1,1],[14,7,3,2],[14,7,4,1],[14,7,5],[14,8,1,1,1,1],[14,8,2,1,1],[14,8,2,2]]
theorem norm278 : (rows278.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos278 : (rows278.map (finiteEnergyTerm 26 X true)).sum = (96021776458715627520000000 : ℤ) := by decide +kernel
theorem neg278 : (rows278.map (finiteEnergyTerm 26 X false)).sum = (96021776458715627520000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
