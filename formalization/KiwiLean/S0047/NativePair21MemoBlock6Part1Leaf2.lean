import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part1_leaf2 : List (List ℕ) := [[4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], [4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]]
theorem mpair6part1_leaf2 : (mrows6part1_leaf2.map (memoTwoSigns 21 u v)).sum = (-1164392814416832000, 1206313912387584000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
