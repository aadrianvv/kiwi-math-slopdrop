import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part0_leaf0 : List (List ℕ) := [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]]
theorem mpair7part0_leaf0 : (mrows7part0_leaf0.map (memoTwoSigns 21 u v)).sum = (411174049366080000, -668918992053312000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
