import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part18 : List (List ℕ) := []
theorem filter_18 : (Middle27Single.range27 18).filter want = part18 := by decide +kernel
theorem known_18 : (part18.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 0 := by decide +kernel
theorem unknown_18 : ((Middle27Single.range27 18).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 275508691524756942520607539200000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
