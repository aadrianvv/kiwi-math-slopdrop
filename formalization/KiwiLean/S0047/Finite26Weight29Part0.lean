import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows290 : List (List ℕ) := [[16,5,1,1,1,1,1],[16,5,2,1,1,1],[16,5,2,2,1],[16,5,3,1,1],[16,5,3,2],[16,5,4,1],[16,5,5],[16,6,1,1,1,1]]
theorem norm290 : (rows290.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos290 : (rows290.map (finiteEnergyTerm 26 X true)).sum = (83795003589639170949120000 : ℤ) := by decide +kernel
theorem neg290 : (rows290.map (finiteEnergyTerm 26 X false)).sum = (83795003589639170949120000 : ℤ) := by decide +kernel
def rows291 : List (List ℕ) := [[16,6,2,1,1],[16,6,2,2],[16,6,3,1],[16,6,4],[16,7,1,1,1],[16,7,2,1],[16,7,3],[16,8,1,1]]
theorem norm291 : (rows291.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos291 : (rows291.map (finiteEnergyTerm 26 X true)).sum = (190443189976452661248000000 : ℤ) := by decide +kernel
theorem neg291 : (rows291.map (finiteEnergyTerm 26 X false)).sum = (190443189976452661248000000 : ℤ) := by decide +kernel
def rows292 : List (List ℕ) := [[16,8,2],[16,9,1],[16,10],[17,1,1,1,1,1,1,1,1,1],[17,2,1,1,1,1,1,1,1],[17,2,2,1,1,1,1,1],[17,2,2,2,1,1,1],[17,2,2,2,2,1]]
theorem norm292 : (rows292.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos292 : (rows292.map (finiteEnergyTerm 26 X true)).sum = (51531686699510720102400000 : ℤ) := by decide +kernel
theorem neg292 : (rows292.map (finiteEnergyTerm 26 X false)).sum = (51531686699510720102400000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
