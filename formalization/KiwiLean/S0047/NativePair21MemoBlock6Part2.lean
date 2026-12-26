import KiwiLean.S0047.NativePair21MemoBlock6Part2Leaf0
import KiwiLean.S0047.NativePair21MemoBlock6Part2Leaf1
import KiwiLean.S0047.NativePair21MemoBlock6Part2Leaf2
import KiwiLean.S0047.NativePair21MemoBlock6Part2Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part2 : List (List ℕ) := mrows6part2_leaf0++mrows6part2_leaf1++mrows6part2_leaf2++mrows6part2_leaf3
theorem mpair6part2 : (mrows6part2.map (memoTwoSigns 21 u v)).sum = (3568339581148742400, 2251529022674131200) := by
  simp only [mrows6part2,List.map_append,List.sum_append,mpair6part2_leaf0,mpair6part2_leaf1,mpair6part2_leaf2,mpair6part2_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
