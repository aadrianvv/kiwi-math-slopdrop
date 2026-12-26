import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part13 : List (List ℕ) := [[13,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[13,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_13 : (Middle27Single.range27 13).filter want = part13 := by decide +kernel
theorem known_13 : (part13.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 12988498526929981440000 := by decide +kernel
theorem unknown_13 : ((Middle27Single.range27 13).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 26720193059951120618914013345280000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
