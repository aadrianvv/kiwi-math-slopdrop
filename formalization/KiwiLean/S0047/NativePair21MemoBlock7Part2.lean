import KiwiLean.S0047.NativePair21MemoBlock7Part2Leaf0
import KiwiLean.S0047.NativePair21MemoBlock7Part2Leaf1
import KiwiLean.S0047.NativePair21MemoBlock7Part2Leaf2
import KiwiLean.S0047.NativePair21MemoBlock7Part2Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part2 : List (List ℕ) := mrows7part2_leaf0++mrows7part2_leaf1++mrows7part2_leaf2++mrows7part2_leaf3
theorem mpair7part2 : (mrows7part2.map (memoTwoSigns 21 u v)).sum = (-3521887098246737700480, -3523610782133084522880) := by
  simp only [mrows7part2,List.map_append,List.sum_append,mpair7part2_leaf0,mpair7part2_leaf1,mpair7part2_leaf2,mpair7part2_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
