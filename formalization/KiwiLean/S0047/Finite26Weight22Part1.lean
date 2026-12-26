import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows223 : List (List ℕ) := [[11,3,3,3,2,2,2],[11,3,3,3,3,1,1,1],[11,3,3,3,3,2,1],[11,3,3,3,3,3],[11,4,1,1,1,1,1,1,1,1,1,1,1],[11,4,2,1,1,1,1,1,1,1,1,1],[11,4,2,2,1,1,1,1,1,1,1],[11,4,2,2,2,1,1,1,1,1]]
theorem norm223 : (rows223.map (sourceTerm 26 X)).sum = (763809585467056128000000 : ℤ) := by decide +kernel
theorem pos223 : (rows223.map (finiteEnergyTerm 26 X true)).sum = (14299965024888177111859200000 : ℤ) := by decide +kernel
theorem neg223 : (rows223.map (finiteEnergyTerm 26 X false)).sum = (10816993315158401168179200000 : ℤ) := by decide +kernel
def rows224 : List (List ℕ) := [[11,4,2,2,2,2,1,1,1],[11,4,2,2,2,2,2,1],[11,4,3,1,1,1,1,1,1,1,1],[11,4,3,2,1,1,1,1,1,1],[11,4,3,2,2,1,1,1,1],[11,4,3,2,2,2,1,1],[11,4,3,2,2,2,2],[11,4,3,3,1,1,1,1,1]]
theorem norm224 : (rows224.map (sourceTerm 26 X)).sum = (4633778151833473843200000 : ℤ) := by decide +kernel
theorem pos224 : (rows224.map (finiteEnergyTerm 26 X true)).sum = (24300587412880381816012800000 : ℤ) := by decide +kernel
theorem neg224 : (rows224.map (finiteEnergyTerm 26 X false)).sum = (7394120524318374656409600000 : ℤ) := by decide +kernel
def rows225 : List (List ℕ) := [[11,4,3,3,2,1,1,1],[11,4,3,3,2,2,1],[11,4,3,3,3,1,1],[11,4,3,3,3,2],[11,4,4,1,1,1,1,1,1,1],[11,4,4,2,1,1,1,1,1],[11,4,4,2,2,1,1,1],[11,4,4,2,2,2,1]]
theorem norm225 : (rows225.map (sourceTerm 26 X)).sum = (3106158980899361587200000 : ℤ) := by decide +kernel
theorem pos225 : (rows225.map (finiteEnergyTerm 26 X true)).sum = (2678898447543099285504000000 : ℤ) := by decide +kernel
theorem neg225 : (rows225.map (finiteEnergyTerm 26 X false)).sum = (2380707185376760573132800000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
