import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part15 : List (List ℕ) := [[15,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_15 : (Middle27Single.range27 15).filter want = part15 := by decide +kernel
theorem known_15 : (part15.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 1515495209260032000 := by decide +kernel
theorem unknown_15 : ((Middle27Single.range27 15).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 1582821937096956099154060369920000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
