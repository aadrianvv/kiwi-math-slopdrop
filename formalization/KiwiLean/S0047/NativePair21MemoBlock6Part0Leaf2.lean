import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part0_leaf2 : List (List ℕ) := [[4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], [4, 2, 2, 2, 2, 2, 2, 2, 2, 1]]
theorem mpair6part0_leaf2 : (mrows6part0_leaf2.map (memoTwoSigns 21 u v)).sum = (382914096624493434000, -341800190979088842000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
