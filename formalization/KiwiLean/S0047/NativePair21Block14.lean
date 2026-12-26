import KiwiLean.S0047.NativePair21Block14Part0
import KiwiLean.S0047.NativePair21Block14Part1
import KiwiLean.S0047.NativePair21Block14Part2
import KiwiLean.S0047.NativePair21Block14Part3
import KiwiLean.S0047.NativePair21Block14Part4
import KiwiLean.S0047.NativePair21Block14Part5
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair14 : (rows14.map (portableTwoSigns 21 u v)).sum = (0, 0) := by
  have E : rows14 = rows14part0++rows14part1++rows14part2++rows14part3++rows14part4++rows14part5 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair14part0,pair14part1,pair14part2,pair14part3,pair14part4,pair14part5]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
