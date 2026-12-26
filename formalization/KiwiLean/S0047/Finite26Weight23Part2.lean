import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows236 : List (List ℕ) := [[11,7,5,3],[11,7,6,1,1],[11,7,6,2],[11,7,7,1],[11,8,1,1,1,1,1,1,1],[11,8,2,1,1,1,1,1],[11,8,2,2,1,1,1],[11,8,2,2,2,1]]
theorem norm236 : (rows236.map (sourceTerm 26 X)).sum = (7419864544537116672000000 : ℤ) := by decide +kernel
theorem pos236 : (rows236.map (finiteEnergyTerm 26 X true)).sum = (351148726758721270579200000 : ℤ) := by decide +kernel
theorem neg236 : (rows236.map (finiteEnergyTerm 26 X false)).sum = (855350345691031692902400000 : ℤ) := by decide +kernel
def rows237 : List (List ℕ) := [[11,8,3,1,1,1,1],[11,8,3,2,1,1],[11,8,3,2,2],[11,8,3,3,1],[11,8,4,1,1,1],[11,8,4,2,1],[11,8,4,3],[11,8,5,1,1]]
theorem norm237 : (rows237.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos237 : (rows237.map (finiteEnergyTerm 26 X true)).sum = (31367113643180438323200000 : ℤ) := by decide +kernel
theorem neg237 : (rows237.map (finiteEnergyTerm 26 X false)).sum = (31367113643180438323200000 : ℤ) := by decide +kernel
def rows238 : List (List ℕ) := [[11,8,5,2],[11,8,6,1],[11,8,7],[11,9,1,1,1,1,1,1],[11,9,2,1,1,1,1],[11,9,2,2,1,1],[11,9,2,2,2],[11,9,3,1,1,1]]
theorem norm238 : (rows238.map (sourceTerm 26 X)).sum = (4888381346989159219200000 : ℤ) := by decide +kernel
theorem pos238 : (rows238.map (finiteEnergyTerm 26 X true)).sum = (43995432122902432972800000 : ℤ) := by decide +kernel
theorem neg238 : (rows238.map (finiteEnergyTerm 26 X false)).sum = (4888381346989159219200000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
