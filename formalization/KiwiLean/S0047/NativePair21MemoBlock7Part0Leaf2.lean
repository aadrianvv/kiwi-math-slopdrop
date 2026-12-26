import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part0_leaf2 : List (List ℕ) := [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], [4, 4, 3, 3, 2, 1, 1, 1, 1, 1], [4, 4, 3, 3, 2, 2, 1, 1, 1]]
theorem mpair7part0_leaf2 : (mrows7part0_leaf2.map (memoTwoSigns 21 u v)).sum = (-2644865779780224000, -636665675982336000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
