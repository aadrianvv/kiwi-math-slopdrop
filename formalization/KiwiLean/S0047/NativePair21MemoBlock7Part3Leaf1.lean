import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part3_leaf1 : List (List ℕ) := [[5, 2, 2, 2, 2, 2, 2, 2, 1, 1]]
theorem mpair7part3_leaf1 : (mrows7part3_leaf1.map (memoTwoSigns 21 u v)).sum = (502451919397524096000, -505928941850876544000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
