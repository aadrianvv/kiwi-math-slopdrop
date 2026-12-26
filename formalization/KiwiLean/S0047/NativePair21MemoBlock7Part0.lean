import KiwiLean.S0047.NativePair21MemoBlock7Part0Leaf0
import KiwiLean.S0047.NativePair21MemoBlock7Part0Leaf1
import KiwiLean.S0047.NativePair21MemoBlock7Part0Leaf2
import KiwiLean.S0047.NativePair21MemoBlock7Part0Leaf3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part0 : List (List ℕ) := mrows7part0_leaf0++mrows7part0_leaf1++mrows7part0_leaf2++mrows7part0_leaf3
theorem mpair7part0 : (mrows7part0.map (memoTwoSigns 21 u v)).sum = (-3186801272438784000, 3634898270395392000) := by
  simp only [mrows7part0,List.map_append,List.sum_append,mpair7part0_leaf0,mpair7part0_leaf1,mpair7part0_leaf2,mpair7part0_leaf3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
