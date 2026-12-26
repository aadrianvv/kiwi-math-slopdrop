import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part24 : List (List ℕ) := []
theorem filter_24 : (Middle27Single.range27 24).filter want = part24 := by decide +kernel
theorem known_24 : (part24.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 0 := by decide +kernel
theorem unknown_24 : ((Middle27Single.range27 24).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 635637754168171307384832000000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
