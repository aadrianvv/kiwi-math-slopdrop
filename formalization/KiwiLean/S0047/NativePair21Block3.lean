import KiwiLean.S0047.NativePair21Block3Part0
import KiwiLean.S0047.NativePair21Block3Part1
import KiwiLean.S0047.NativePair21Block3Part2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair3 : (rows3.map (portableTwoSigns 21 u v)).sum = (30177932488307604000, 19711262289466107360) := by
  have E : rows3 = rows3part0++rows3part1++rows3part2 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair3part0,pair3part1,pair3part2]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
