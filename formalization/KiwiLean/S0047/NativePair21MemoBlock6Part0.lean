import KiwiLean.S0047.NativePair21MemoBlock6Part0Leaf0
import KiwiLean.S0047.NativePair21MemoBlock6Part0Leaf1
import KiwiLean.S0047.NativePair21MemoBlock6Part0Leaf2
import KiwiLean.S0047.NativePair21MemoBlock6Part0Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part0 : List (List ℕ) := mrows6part0_leaf0++mrows6part0_leaf1++mrows6part0_leaf2++mrows6part0_leaf3
theorem mpair6part0 : (mrows6part0.map (memoTwoSigns 21 u v)).sum = (12798260237802414735360, 11953840416264403937280) := by
  simp only [mrows6part0,List.map_append,List.sum_append,mpair6part0_leaf0,mpair6part0_leaf1,mpair6part0_leaf2,mpair6part0_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
