import KiwiLean.S0047.NativePair21MemoBlock6Part1Leaf0
import KiwiLean.S0047.NativePair21MemoBlock6Part1Leaf1
import KiwiLean.S0047.NativePair21MemoBlock6Part1Leaf2
import KiwiLean.S0047.NativePair21MemoBlock6Part1Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part1 : List (List ℕ) := mrows6part1_leaf0++mrows6part1_leaf1++mrows6part1_leaf2++mrows6part1_leaf3
theorem mpair6part1 : (mrows6part1.map (memoTwoSigns 21 u v)).sum = (-20890906930737043200, -76921049651846400) := by
  simp only [mrows6part1,List.map_append,List.sum_append,mpair6part1_leaf0,mpair6part1_leaf1,mpair6part1_leaf2,mpair6part1_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
