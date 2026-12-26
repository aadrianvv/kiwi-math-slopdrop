import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part2_leaf3 : List (List ℕ) := [[4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair6part2_leaf3 : (mrows6part2_leaf3.map (memoTwoSigns 21 u v)).sum = (3242286596931782400, 2727878470648531200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
