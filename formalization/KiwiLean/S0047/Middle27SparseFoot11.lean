import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part11 : List (List ℕ) := [[11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,2,2,2,2,1,1,1,1,1,1],[11,2,2,2,2,2,2,1,1,1,1],[11,2,2,2,2,2,2,2,1,1],[11,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[11,3,3,1,1,1,1,1,1,1,1,1,1],[11,5,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_11 : (Middle27Single.range27 11).filter want = part11 := by decide +kernel
theorem known_11 : (part11.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 930982524398115291648000 := by decide +kernel
theorem unknown_11 : ((Middle27Single.range27 11).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 48467419899135110750729127719808000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
