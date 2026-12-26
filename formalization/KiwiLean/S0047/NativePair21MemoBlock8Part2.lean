import KiwiLean.S0047.NativePair21MemoBlock8Part2Leaf0
import KiwiLean.S0047.NativePair21MemoBlock8Part2Leaf1
import KiwiLean.S0047.NativePair21MemoBlock8Part2Leaf2
import KiwiLean.S0047.NativePair21MemoBlock8Part2Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part2 : List (List ℕ) := mrows8part2_leaf0++mrows8part2_leaf1++mrows8part2_leaf2++mrows8part2_leaf3
theorem mpair8part2 : (mrows8part2.map (memoTwoSigns 21 u v)).sum = (-21533970472580966400, -4144052473456896000) := by
  simp only [mrows8part2,List.map_append,List.sum_append,mpair8part2_leaf0,mpair8part2_leaf1,mpair8part2_leaf2,mpair8part2_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
