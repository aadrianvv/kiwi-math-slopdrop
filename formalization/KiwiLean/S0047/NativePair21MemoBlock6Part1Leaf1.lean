import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part1_leaf1 : List (List ℕ) := [[4, 3, 2, 2, 2, 2, 2, 2, 1, 1], [4, 3, 2, 2, 2, 2, 2, 2, 2], [4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair6part1_leaf1 : (mrows6part1_leaf1.map (memoTwoSigns 21 u v)).sum = (-11428993641524659200, -11445100353893606400) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
