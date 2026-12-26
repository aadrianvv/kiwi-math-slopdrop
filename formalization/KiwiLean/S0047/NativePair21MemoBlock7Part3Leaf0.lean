import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part3_leaf0 : List (List ℕ) := [[5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]]
theorem mpair7part3_leaf0 : (mrows7part3_leaf0.map (memoTwoSigns 21 u v)).sum = (-257780043540520300800, 263216734771153363200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
