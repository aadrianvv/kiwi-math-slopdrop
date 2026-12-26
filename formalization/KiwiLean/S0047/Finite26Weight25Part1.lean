import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows253 : List (List ℕ) := [[12,7,3,1,1,1,1],[12,7,3,2,1,1],[12,7,3,2,2],[12,7,3,3,1],[12,7,4,1,1,1],[12,7,4,2,1],[12,7,4,3],[12,7,5,1,1]]
theorem norm253 : (rows253.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos253 : (rows253.map (finiteEnergyTerm 26 X true)).sum = (41822818190907251097600000 : ℤ) := by decide +kernel
theorem neg253 : (rows253.map (finiteEnergyTerm 26 X false)).sum = (41822818190907251097600000 : ℤ) := by decide +kernel
def rows254 : List (List ℕ) := [[12,7,5,2],[12,7,6,1],[12,7,7],[12,8,1,1,1,1,1,1],[12,8,2,1,1,1,1],[12,8,2,2,1,1],[12,8,2,2,2],[12,8,3,1,1,1]]
theorem norm254 : (rows254.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos254 : (rows254.map (finiteEnergyTerm 26 X true)).sum = (1857213572229748673740800000 : ℤ) := by decide +kernel
theorem neg254 : (rows254.map (finiteEnergyTerm 26 X false)).sum = (1857213572229748673740800000 : ℤ) := by decide +kernel
def rows255 : List (List ℕ) := [[12,8,3,2,1],[12,8,3,3],[12,8,4,1,1],[12,8,4,2],[12,8,5,1],[12,8,6],[12,9,1,1,1,1,1],[12,9,2,1,1,1]]
theorem norm255 : (rows255.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos255 : (rows255.map (finiteEnergyTerm 26 X true)).sum = (118000094181488315596800000 : ℤ) := by decide +kernel
theorem neg255 : (rows255.map (finiteEnergyTerm 26 X false)).sum = (118000094181488315596800000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
