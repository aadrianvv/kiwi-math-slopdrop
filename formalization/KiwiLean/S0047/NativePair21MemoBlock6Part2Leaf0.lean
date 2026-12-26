import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part2_leaf0 : List (List ℕ) := [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], [4, 3, 3, 3, 2, 2, 1, 1, 1, 1], [4, 3, 3, 3, 2, 2, 2, 1, 1]]
theorem mpair6part2_leaf0 : (mrows6part2_leaf0.map (memoTwoSigns 21 u v)).sum = (290737421694720000, -402104637462528000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
