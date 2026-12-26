import KiwiLean.S0047.NativePair21Block13Part0
import KiwiLean.S0047.NativePair21Block13Part1
import KiwiLean.S0047.NativePair21Block13Part2
import KiwiLean.S0047.NativePair21Block13Part3
import KiwiLean.S0047.NativePair21Block13Part4
import KiwiLean.S0047.NativePair21Block13Part5
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair13 : (rows13.map (portableTwoSigns 21 u v)).sum = (101370917007360000, 152056375511040000) := by
  have E : rows13 = rows13part0++rows13part1++rows13part2++rows13part3++rows13part4++rows13part5 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair13part0,pair13part1,pair13part2,pair13part3,pair13part4,pair13part5]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
