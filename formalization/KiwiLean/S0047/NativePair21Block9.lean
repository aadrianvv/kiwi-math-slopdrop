import KiwiLean.S0047.NativePair21Block9Part0
import KiwiLean.S0047.NativePair21Block9Part1
import KiwiLean.S0047.NativePair21Block9Part2
import KiwiLean.S0047.NativePair21Block9Part3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair9 : (rows9.map (portableTwoSigns 21 u v)).sum = (68791064563072051200, 82382407805617920000) := by
  have E : rows9 = rows9part0++rows9part1++rows9part2++rows9part3 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair9part0,pair9part1,pair9part2,pair9part3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
