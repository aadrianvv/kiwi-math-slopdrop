import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part2_leaf0 : List (List ℕ) := [[4, 4, 4, 3, 3, 2, 1], [4, 4, 4, 3, 3, 3], [4, 4, 4, 4, 1, 1, 1, 1, 1]]
theorem mpair7part2_leaf0 : (mrows7part2_leaf0.map (memoTwoSigns 21 u v)).sum = (58209081250320000, -603711328396176000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
