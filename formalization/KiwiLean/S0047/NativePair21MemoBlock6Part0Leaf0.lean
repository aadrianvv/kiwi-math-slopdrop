import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part0_leaf0 : List (List ℕ) := [[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair6part0_leaf0 : (mrows6part0_leaf0.map (memoTwoSigns 21 u v)).sum = (12352471680423363849360, 12349796074470306532080) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
