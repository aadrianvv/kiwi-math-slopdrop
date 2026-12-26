import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part9 : List (List ℕ) := [[9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,2,2,1,1,1,1,1,1,1,1],[9,2,2,2,2,2,2,1,1,1,1,1,1],[9,2,2,2,2,2,2,2,1,1,1,1],[9,2,2,2,2,2,2,2,2,1,1],[9,2,2,2,2,2,2,2,2,2],[9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[9,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[9,4,4,1,1,1,1,1,1,1,1,1,1],[9,5,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,7,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_9 : (Middle27Single.range27 9).filter want = part9 := by decide +kernel
theorem known_9 : (part9.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 628808143469056911360000 := by decide +kernel
theorem unknown_9 : ((Middle27Single.range27 9).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 183712361704144824591426089575872000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
