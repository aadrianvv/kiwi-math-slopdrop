import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part16 : List (List ℕ) := []
theorem filter_16 : (Middle27Single.range27 16).filter want = part16 := by decide +kernel
theorem known_16 : (part16.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 0 := by decide +kernel
theorem unknown_16 : ((Middle27Single.range27 16).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 3246047873637838978973976391680000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
