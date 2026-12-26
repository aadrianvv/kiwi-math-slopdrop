import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,2,1]]
theorem filter_2 : (Middle27Single.range27 2).filter want = part2 := by decide +kernel
theorem known_2 : (part2.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 3191302755841456152000 := by decide +kernel
theorem unknown_2 : ((Middle27Single.range27 2).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 48352035683451237177730701749543829 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
