import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part1_leaf1 : List (List ℕ) := [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], [4, 4, 4, 2, 2, 1, 1, 1, 1, 1], [4, 4, 4, 2, 2, 2, 1, 1, 1]]
theorem mpair7part1_leaf1 : (mrows7part1_leaf1.map (memoTwoSigns 21 u v)).sum = (-5101966574568864000, -3245928440987232000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
