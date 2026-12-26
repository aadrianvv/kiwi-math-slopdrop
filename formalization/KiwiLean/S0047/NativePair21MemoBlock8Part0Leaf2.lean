import KiwiLean.S0047.NativePair21MemoBlock8Part0Leaf2Leaf0
import KiwiLean.S0047.NativePair21MemoBlock8Part0Leaf2Leaf1
import KiwiLean.S0047.NativePair21MemoBlock8Part0Leaf2Leaf2
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part0_leaf2 : List (List ℕ) := mrows8part0_leaf2_leaf0++mrows8part0_leaf2_leaf1++mrows8part0_leaf2_leaf2
theorem mpair8part0_leaf2 : (mrows8part0_leaf2.map (memoTwoSigns 21 u v)).sum = (4276097009745200640, -174511441557573120) := by
  simp only [mrows8part0_leaf2,List.map_append,List.sum_append,mpair8part0_leaf2_leaf0,mpair8part0_leaf2_leaf1,mpair8part0_leaf2_leaf2]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
