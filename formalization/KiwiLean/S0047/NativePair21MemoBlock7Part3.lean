import KiwiLean.S0047.NativePair21MemoBlock7Part3Leaf0
import KiwiLean.S0047.NativePair21MemoBlock7Part3Leaf1
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part3 : List (List ℕ) := mrows7part3_leaf0++mrows7part3_leaf1
theorem mpair7part3 : (mrows7part3.map (memoTwoSigns 21 u v)).sum = (244671875857003795200, -242712207079723180800) := by
  simp only [mrows7part3,List.map_append,List.sum_append,mpair7part3_leaf0,mpair7part3_leaf1]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
