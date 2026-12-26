import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part14 : List (List ℕ) := [[14,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_14 : (Middle27Single.range27 14).filter want = part14 := by decide +kernel
theorem known_14 : (part14.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 974246920238592000000 := by decide +kernel
theorem unknown_14 : ((Middle27Single.range27 14).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 44678867246566696385609573606400000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
