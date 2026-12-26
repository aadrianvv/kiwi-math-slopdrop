import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part2_leaf1 : List (List ℕ) := [[4, 4, 4, 4, 2, 1, 1, 1], [4, 4, 4, 4, 2, 2, 1], [4, 4, 4, 4, 3, 1, 1]]
theorem mpair7part2_leaf1 : (mrows7part2_leaf1.map (memoTwoSigns 21 u v)).sum = (30859128645705360000, -24672334867099920000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
