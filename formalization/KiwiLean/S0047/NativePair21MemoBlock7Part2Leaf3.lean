import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part2_leaf3 : List (List ℕ) := [[5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair7part2_leaf3 : (mrows7part2_leaf3.map (memoTwoSigns 21 u v)).sum = (514251775656017118720, 524724302514333841920) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
