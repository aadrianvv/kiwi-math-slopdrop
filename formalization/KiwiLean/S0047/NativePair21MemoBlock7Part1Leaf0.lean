import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows7part1_leaf0 : List (List ℕ) := [[4, 4, 3, 3, 3, 2, 2], [4, 4, 3, 3, 3, 3, 1], [4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair7part1_leaf0 : (mrows7part1_leaf0.map (memoTwoSigns 21 u v)).sum = (-36383057528689872000, -36384412660740144000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
