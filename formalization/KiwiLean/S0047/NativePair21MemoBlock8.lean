import KiwiLean.S0047.NativePair21MemoBlock8Part0
import KiwiLean.S0047.NativePair21MemoBlock8Part1
import KiwiLean.S0047.NativePair21MemoBlock8Part2
import KiwiLean.S0047.NativePair21MemoBlock8Part3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mpair8 : (rows8.map (memoTwoSigns 21 u v)).sum = (-72959177728732014720, 69371677870994378880) := by
  have E : rows8 = mrows8part0++mrows8part1++mrows8part2++mrows8part3 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,mpair8part0,mpair8part1,mpair8part2,mpair8part3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
