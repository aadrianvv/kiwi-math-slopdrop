import KiwiLean.S0047.NativePair21MemoBlock8Part0Leaf0
import KiwiLean.S0047.NativePair21MemoBlock8Part0Leaf1
import KiwiLean.S0047.NativePair21MemoBlock8Part0Leaf2
import KiwiLean.S0047.NativePair21MemoBlock8Part0Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part0 : List (List ℕ) := mrows8part0_leaf0++mrows8part0_leaf1++mrows8part0_leaf2++mrows8part0_leaf3
theorem mpair8part0 : (mrows8part0.map (memoTwoSigns 21 u v)).sum = (-77129779996248819840, 48797879583632699520) := by
  simp only [mrows8part0,List.map_append,List.sum_append,mpair8part0_leaf0,mpair8part0_leaf1,mpair8part0_leaf2,mpair8part0_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
