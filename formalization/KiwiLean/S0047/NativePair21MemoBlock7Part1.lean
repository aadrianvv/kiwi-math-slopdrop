import KiwiLean.S0047.NativePair21MemoBlock7Part1Leaf0
import KiwiLean.S0047.NativePair21MemoBlock7Part1Leaf1
import KiwiLean.S0047.NativePair21MemoBlock7Part1Leaf2
import KiwiLean.S0047.NativePair21MemoBlock7Part1Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part1 : List (List ℕ) := mrows7part1_leaf0++mrows7part1_leaf1++mrows7part1_leaf2++mrows7part1_leaf3
theorem mpair7part1 : (mrows7part1.map (memoTwoSigns 21 u v)).sum = (-32489226375173568000, -43357385418355008000) := by
  simp only [mrows7part1,List.map_append,List.sum_append,mpair7part1_leaf0,mpair7part1_leaf1,mpair7part1_leaf2,mpair7part1_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
