import KiwiLean.S0047.NativePair21MemoBlock8Part1Leaf0
import KiwiLean.S0047.NativePair21MemoBlock8Part1Leaf1
import KiwiLean.S0047.NativePair21MemoBlock8Part1Leaf2
import KiwiLean.S0047.NativePair21MemoBlock8Part1Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part1 : List (List ℕ) := mrows8part1_leaf0++mrows8part1_leaf1++mrows8part1_leaf2++mrows8part1_leaf3
theorem mpair8part1 : (mrows8part1.map (memoTwoSigns 21 u v)).sum = (25633613098192619520, 24688941277079439360) := by
  simp only [mrows8part1,List.map_append,List.sum_append,mpair8part1_leaf0,mpair8part1_leaf1,mpair8part1_leaf2,mpair8part1_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
