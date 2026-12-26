import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows286 : List (List ℕ) := [[15,7,3,1],[15,7,4],[15,8,1,1,1],[15,8,2,1],[15,8,3],[15,9,1,1],[15,9,2],[15,10,1]]
theorem norm286 : (rows286.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos286 : (rows286.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg286 : (rows286.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
def rows287 : List (List ℕ) := [[15,11],[16,1,1,1,1,1,1,1,1,1,1],[16,2,1,1,1,1,1,1,1,1],[16,2,2,1,1,1,1,1,1],[16,2,2,2,1,1,1,1],[16,2,2,2,2,1,1],[16,2,2,2,2,2],[16,3,1,1,1,1,1,1,1]]
theorem norm287 : (rows287.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos287 : (rows287.map (finiteEnergyTerm 26 X true)).sum = (52958492057721230929428480000 : ℤ) := by decide +kernel
theorem neg287 : (rows287.map (finiteEnergyTerm 26 X false)).sum = (52958492057721230929428480000 : ℤ) := by decide +kernel
def rows288 : List (List ℕ) := [[16,3,2,1,1,1,1,1],[16,3,2,2,1,1,1],[16,3,2,2,2,1],[16,3,3,1,1,1,1],[16,3,3,2,1,1],[16,3,3,2,2],[16,3,3,3,1],[16,4,1,1,1,1,1,1]]
theorem norm288 : (rows288.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos288 : (rows288.map (finiteEnergyTerm 26 X true)).sum = (1283313260560279044096000000 : ℤ) := by decide +kernel
theorem neg288 : (rows288.map (finiteEnergyTerm 26 X false)).sum = (1283313260560279044096000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
