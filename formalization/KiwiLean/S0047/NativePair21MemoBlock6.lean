import KiwiLean.S0047.NativePair21MemoBlock6Part0
import KiwiLean.S0047.NativePair21MemoBlock6Part1
import KiwiLean.S0047.NativePair21MemoBlock6Part2
import KiwiLean.S0047.NativePair21MemoBlock6Part3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mpair6 : (rows6.map (memoTwoSigns 21 u v)).sum = (12757693688764507042560, 11959090417229489614080) := by
  have E : rows6 = mrows6part0++mrows6part1++mrows6part2++mrows6part3 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,mpair6part0,mpair6part1,mpair6part2,mpair6part3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
