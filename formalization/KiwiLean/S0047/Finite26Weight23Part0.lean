import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows230 : List (List ℕ) := [[11,5,5,2,2,1],[11,5,5,3,1,1],[11,5,5,3,2],[11,5,5,4,1],[11,5,5,5],[11,6,1,1,1,1,1,1,1,1,1],[11,6,2,1,1,1,1,1,1,1],[11,6,2,2,1,1,1,1,1]]
theorem norm230 : (rows230.map (sourceTerm 26 X)).sum = (545578275333611520000000 : ℤ) := by decide +kernel
theorem pos230 : (rows230.map (finiteEnergyTerm 26 X true)).sum = (5959760685175538841600000000 : ℤ) := by decide +kernel
theorem neg230 : (rows230.map (finiteEnergyTerm 26 X false)).sum = (4192087073094637516800000000 : ℤ) := by decide +kernel
def rows231 : List (List ℕ) := [[11,6,2,2,2,1,1,1],[11,6,2,2,2,2,1],[11,6,3,1,1,1,1,1,1],[11,6,3,2,1,1,1,1],[11,6,3,2,2,1,1],[11,6,3,2,2,2],[11,6,3,3,1,1,1],[11,6,3,3,2,1]]
theorem norm231 : (rows231.map (sourceTerm 26 X)).sum = (3819047927335280640000000 : ℤ) := by decide +kernel
theorem pos231 : (rows231.map (finiteEnergyTerm 26 X true)).sum = (26692509869003750329958400000 : ℤ) := by decide +kernel
theorem neg231 : (rows231.map (finiteEnergyTerm 26 X false)).sum = (23557835330246951980646400000 : ℤ) := by decide +kernel
def rows232 : List (List ℕ) := [[11,6,3,3,3],[11,6,4,1,1,1,1,1],[11,6,4,2,1,1,1],[11,6,4,2,2,1],[11,6,4,3,1,1],[11,6,4,3,2],[11,6,4,4,1],[11,6,5,1,1,1,1]]
theorem norm232 : (rows232.map (sourceTerm 26 X)).sum = (3055238341868224512000000 : ℤ) := by decide +kernel
theorem pos232 : (rows232.map (finiteEnergyTerm 26 X true)).sum = (347533361387510538240000000 : ℤ) := by decide +kernel
theorem neg232 : (rows232.map (finiteEnergyTerm 26 X false)).sum = (567510522002022703104000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
