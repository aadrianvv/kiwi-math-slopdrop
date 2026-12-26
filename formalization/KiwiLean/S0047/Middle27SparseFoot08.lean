import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def part8 : List (List ℕ) := [[8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,2,1,1,1,1,1,1,1],[8,2,2,2,2,2,2,2,1,1,1,1,1],[8,2,2,2,2,2,2,2,2,1,1,1],[8,2,2,2,2,2,2,2,2,2,1],[8,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,2,1,1,1,1,1,1,1,1],[8,3,2,2,2,2,2,1,1,1,1,1,1],[8,3,2,2,2,2,2,2,1,1,1,1],[8,3,2,2,2,2,2,2,2,1,1],[8,3,2,2,2,2,2,2,2,2],[8,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,2,2,1,1,1,1,1,1,1],[8,4,2,2,2,2,2,1,1,1,1,1],[8,4,2,2,2,2,2,2,1,1,1],[8,4,2,2,2,2,2,2,2,1],[8,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,6,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,8,1,1,1,1,1,1,1,1,1,1,1]]
theorem filter_8 : (Middle27Single.range27 8).filter want = part8 := by decide +kernel
theorem known_8 : (part8.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = 594816094328661773568000 := by decide +kernel
theorem unknown_8 : ((Middle27Single.range27 8).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = 277725902623874684036757300262662000 := by decide +kernel
end KiwiLean.S0047.Middle27Sparse
