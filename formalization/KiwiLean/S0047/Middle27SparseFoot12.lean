import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part12 : List (List ℕ) := [[12,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[12,2,2,2,2,2,1,1,1,1,1],[12,2,2,2,2,2,2,1,1,1],[12,2,2,2,2,2,2,2,1],[12,4,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_12 : (Middle27Single.range27 12).filter want = part12 := by decide +kernel
theorem known_12 : (part12.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 774145262794209546240000 := by decide +kernel
theorem unknown_12 : ((Middle27Single.range27 12).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 65041307259558092377610324428800000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
