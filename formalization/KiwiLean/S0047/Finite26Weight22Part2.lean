import KiwiLean.S0047.FiniteOracle26NativeWeights

namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows226 : List (List ℕ) := [[11,4,4,3,1,1,1,1],[11,4,4,3,2,1,1],[11,4,4,3,2,2],[11,4,4,3,3,1],[11,4,4,4,1,1,1],[11,4,4,4,2,1],[11,4,4,4,3],[11,5,1,1,1,1,1,1,1,1,1,1]]
theorem norm226 : (rows226.map (sourceTerm 26 X)).sum = (1318480832056227840000000 : ℤ) := by decide +kernel
theorem pos226 : (rows226.map (finiteEnergyTerm 26 X true)).sum = (1649183103649696462848000000 : ℤ) := by decide +kernel
theorem neg226 : (rows226.map (finiteEnergyTerm 26 X false)).sum = (1535921053690438711296000000 : ℤ) := by decide +kernel
def rows227 : List (List ℕ) := [[11,5,2,1,1,1,1,1,1,1,1],[11,5,2,2,1,1,1,1,1,1],[11,5,2,2,2,1,1,1,1],[11,5,2,2,2,2,1,1],[11,5,2,2,2,2,2],[11,5,3,1,1,1,1,1,1,1],[11,5,3,2,1,1,1,1,1],[11,5,3,2,2,1,1,1]]
theorem norm227 : (rows227.map (sourceTerm 26 X)).sum = (3759034317048583372800000 : ℤ) := by decide +kernel
theorem pos227 : (rows227.map (finiteEnergyTerm 26 X true)).sum = (1406440780199763801292800000 : ℤ) := by decide +kernel
theorem neg227 : (rows227.map (finiteEnergyTerm 26 X false)).sum = (2572450670242758341836800000 : ℤ) := by decide +kernel
def rows228 : List (List ℕ) := [[11,5,3,2,2,2,1],[11,5,3,3,1,1,1,1],[11,5,3,3,2,1,1],[11,5,3,3,2,2],[11,5,3,3,3,1],[11,5,4,1,1,1,1,1,1],[11,5,4,2,1,1,1,1],[11,5,4,2,2,1,1]]
theorem norm228 : (rows228.map (sourceTerm 26 X)).sum = (1782222366089797632000000 : ℤ) := by decide +kernel
theorem pos228 : (rows228.map (finiteEnergyTerm 26 X true)).sum = (217787573136173270630400000 : ℤ) := by decide +kernel
theorem neg228 : (rows228.map (finiteEnergyTerm 26 X false)).sum = (275226053963295891456000000 : ℤ) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeWeights
