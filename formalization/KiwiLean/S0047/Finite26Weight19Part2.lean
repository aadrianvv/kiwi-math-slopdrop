import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows196 : List (List ℕ) := [[10,3,3,2,2,2,1,1,1,1],[10,3,3,2,2,2,2,1,1],[10,3,3,2,2,2,2,2],[10,3,3,3,1,1,1,1,1,1,1],[10,3,3,3,2,1,1,1,1,1],[10,3,3,3,2,2,1,1,1],[10,3,3,3,2,2,2,1],[10,3,3,3,3,1,1,1,1]]
theorem norm196 : (rows196.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos196 : (rows196.map (finiteEnergyTerm 26 X true)).sum = (26037380486313289123430400000 : ℤ) := by decide +kernel
theorem neg196 : (rows196.map (finiteEnergyTerm 26 X false)).sum = (26037380486313289123430400000 : ℤ) := by decide +kernel
def rows197 : List (List ℕ) := [[10,3,3,3,3,2,1,1],[10,3,3,3,3,2,2],[10,3,3,3,3,3,1],[10,4,1,1,1,1,1,1,1,1,1,1,1,1],[10,4,2,1,1,1,1,1,1,1,1,1,1],[10,4,2,2,1,1,1,1,1,1,1,1],[10,4,2,2,2,1,1,1,1,1,1],[10,4,2,2,2,2,1,1,1,1]]
theorem norm197 : (rows197.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos197 : (rows197.map (finiteEnergyTerm 26 X true)).sum = (756880962455812039247001600000 : ℤ) := by decide +kernel
theorem neg197 : (rows197.map (finiteEnergyTerm 26 X false)).sum = (756880962455812039247001600000 : ℤ) := by decide +kernel
def rows198 : List (List ℕ) := [[10,4,2,2,2,2,2,1,1],[10,4,2,2,2,2,2,2],[10,4,3,1,1,1,1,1,1,1,1,1],[10,4,3,2,1,1,1,1,1,1,1],[10,4,3,2,2,1,1,1,1,1],[10,4,3,2,2,2,1,1,1],[10,4,3,2,2,2,2,1],[10,4,3,3,1,1,1,1,1,1]]
theorem norm198 : (rows198.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos198 : (rows198.map (finiteEnergyTerm 26 X true)).sum = (834399676555560779279616000000 : ℤ) := by decide +kernel
theorem neg198 : (rows198.map (finiteEnergyTerm 26 X false)).sum = (834399676555560779279616000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
