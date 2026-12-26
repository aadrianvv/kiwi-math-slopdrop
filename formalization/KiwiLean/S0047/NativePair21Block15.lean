import KiwiLean.S0047.NativePair21Block15Part0
import KiwiLean.S0047.NativePair21Block15Part1
import KiwiLean.S0047.NativePair21Block15Part2
import KiwiLean.S0047.NativePair21Block15Part3
import KiwiLean.S0047.NativePair21Block15Part4
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair15 : (rows15.map (portableTwoSigns 21 u v)).sum = (0, 0) := by
  have E : rows15 = rows15part0++rows15part1++rows15part2++rows15part3++rows15part4 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair15part0,pair15part1,pair15part2,pair15part3,pair15part4]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
