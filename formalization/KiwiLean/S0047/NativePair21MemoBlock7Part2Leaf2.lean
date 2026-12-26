import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part2_leaf2 : List (List ℕ) := [[4, 4, 4, 4, 3, 2], [4, 4, 4, 4, 4, 1], [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair7part2_leaf2 : (mrows7part2_leaf2.map (memoTwoSigns 21 u v)).sum = (-4067056211629710499200, -4023059038451922268800) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
