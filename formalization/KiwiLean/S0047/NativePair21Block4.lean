import KiwiLean.S0047.NativePair21Block4Part0
import KiwiLean.S0047.NativePair21Block4Part1
import KiwiLean.S0047.NativePair21Block4Part2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair4 : (rows4.map (portableTwoSigns 21 u v)).sum = (-805142028154464000, 161221995923788800) := by
  have E : rows4 = rows4part0++rows4part1++rows4part2 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair4part0,pair4part1,pair4part2]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
