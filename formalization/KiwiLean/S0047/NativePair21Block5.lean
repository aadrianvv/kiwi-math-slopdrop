import KiwiLean.S0047.NativePair21Block5Part0
import KiwiLean.S0047.NativePair21Block5Part1
import KiwiLean.S0047.NativePair21Block5Part2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair5 : (rows5.map (portableTwoSigns 21 u v)).sum = (-766758352808448000, -216539542162944000) := by
  have E : rows5 = rows5part0++rows5part1++rows5part2 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair5part0,pair5part1,pair5part2]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
