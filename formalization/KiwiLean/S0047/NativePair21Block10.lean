import KiwiLean.S0047.NativePair21Block10Part0
import KiwiLean.S0047.NativePair21Block10Part1
import KiwiLean.S0047.NativePair21Block10Part2
import KiwiLean.S0047.NativePair21Block10Part3
import KiwiLean.S0047.NativePair21Block10Part4
import KiwiLean.S0047.NativePair21Block10Part5
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair10 : (rows10.map (portableTwoSigns 21 u v)).sum = (-6747700784746521600, 3409628895492019200) := by
  have E : rows10 = rows10part0++rows10part1++rows10part2++rows10part3++rows10part4++rows10part5 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair10part0,pair10part1,pair10part2,pair10part3,pair10part4,pair10part5]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
