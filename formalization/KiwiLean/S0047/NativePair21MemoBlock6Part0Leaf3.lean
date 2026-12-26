import KiwiLean.S0047.NativePair21MemoBlock6Part0Leaf3Leaf0
import KiwiLean.S0047.NativePair21MemoBlock6Part0Leaf3Leaf1
import KiwiLean.S0047.NativePair21MemoBlock6Part0Leaf3Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part0_leaf3 : List (List ℕ) := mrows6part0_leaf3_leaf0++mrows6part0_leaf3_leaf1++mrows6part0_leaf3_leaf2
theorem mpair6part0_leaf3 : (mrows6part0_leaf3.map (memoTwoSigns 21 u v)).sum = (6059771225930822400, 6108906285984902400) := by
  simp only [mrows6part0_leaf3,List.map_append,List.sum_append,mpair6part0_leaf3_leaf0,mpair6part0_leaf3_leaf1,mpair6part0_leaf3_leaf2]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
