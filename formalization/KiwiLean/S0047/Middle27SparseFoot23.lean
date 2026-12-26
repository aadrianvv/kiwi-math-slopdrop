import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part23 : List (List ℕ) := []
theorem filter_23 : (Middle27Single.range27 23).filter want = part23 := by decide +kernel
theorem known_23 : (part23.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 0 := by decide +kernel
theorem unknown_23 : ((Middle27Single.range27 23).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 134453866257339652767744000000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
