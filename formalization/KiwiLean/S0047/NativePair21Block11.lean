import KiwiLean.S0047.NativePair21Block11Part0
import KiwiLean.S0047.NativePair21Block11Part1
import KiwiLean.S0047.NativePair21Block11Part2
import KiwiLean.S0047.NativePair21Block11Part3
import KiwiLean.S0047.NativePair21Block11Part4
import KiwiLean.S0047.NativePair21Block11Part5
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair11 : (rows11.map (portableTwoSigns 21 u v)).sum = (1255450296565745280000, 1240741798886798208000) := by
  have E : rows11 = rows11part0++rows11part1++rows11part2++rows11part3++rows11part4++rows11part5 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair11part0,pair11part1,pair11part2,pair11part3,pair11part4,pair11part5]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
