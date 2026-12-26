import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows256 : List (List ℕ) := [[12,9,2,2,1],[12,9,3,1,1],[12,9,3,2],[12,9,4,1],[12,9,5],[12,10,1,1,1,1],[12,10,2,1,1],[12,10,2,2]]
theorem norm256 : (rows256.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos256 : (rows256.map (finiteEnergyTerm 26 X true)).sum = (89620324694801252352000000 : ℤ) := by decide +kernel
theorem neg256 : (rows256.map (finiteEnergyTerm 26 X false)).sum = (89620324694801252352000000 : ℤ) := by decide +kernel
def rows257 : List (List ℕ) := [[12,10,3,1],[12,10,4],[12,11,1,1,1],[12,11,2,1],[12,11,3],[12,12,1,1],[12,12,2],[13,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem norm257 : (rows257.map (sourceTerm 26 X)).sum = (1277919444722166005760000 : ℤ) := by decide +kernel
theorem pos257 : (rows257.map (finiteEnergyTerm 26 X true)).sum = (327843007041782636328670986240000 : ℤ) := by decide +kernel
theorem neg257 : (rows257.map (finiteEnergyTerm 26 X false)).sum = (327761138410475955485677977600000 : ℤ) := by decide +kernel
def rows258 : List (List ℕ) := [[13,2,1,1,1,1,1,1,1,1,1,1,1],[13,2,2,1,1,1,1,1,1,1,1,1],[13,2,2,2,1,1,1,1,1,1,1],[13,2,2,2,2,1,1,1,1,1],[13,2,2,2,2,2,1,1,1],[13,2,2,2,2,2,2,1],[13,3,1,1,1,1,1,1,1,1,1,1],[13,3,2,1,1,1,1,1,1,1,1]]
theorem norm258 : (rows258.map (sourceTerm 26 X)).sum = (6565773930275823943680000 : ℤ) := by decide +kernel
theorem pos258 : (rows258.map (finiteEnergyTerm 26 X true)).sum = (1065630106940335743821414400000 : ℤ) := by decide +kernel
theorem neg258 : (rows258.map (finiteEnergyTerm 26 X false)).sum = (682665781457885706430709760000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
