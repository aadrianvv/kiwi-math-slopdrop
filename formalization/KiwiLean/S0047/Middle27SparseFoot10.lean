import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part10 : List (List ℕ) := [[10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[10,2,2,2,2,1,1,1,1,1,1,1,1,1],[10,2,2,2,2,2,1,1,1,1,1,1,1],[10,2,2,2,2,2,2,1,1,1,1,1],[10,2,2,2,2,2,2,2,1,1,1],[10,2,2,2,2,2,2,2,2,1],[10,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[10,3,2,2,2,2,2,1,1,1,1],[10,3,2,2,2,2,2,2,1,1],[10,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,6,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_10 : (Middle27Single.range27 10).filter want = part10 := by decide +kernel
theorem known_10 : (part10.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 1708252117430117407948800 := by decide +kernel
theorem unknown_10 : ((Middle27Single.range27 10).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 126110190669353063196442805584598400 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
