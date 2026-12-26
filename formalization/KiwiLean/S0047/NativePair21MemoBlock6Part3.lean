import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part3 : List (List ℕ) := [[4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], [4, 4, 2, 2, 2, 2, 2, 1, 1, 1], [4, 4, 2, 2, 2, 2, 2, 2, 1]]
theorem mpair6part3 : (mrows6part3.map (memoTwoSigns 21 u v)).sum = (-23243981688319392000, 3075392992063392000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
