import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part3 : List (List ℕ) := [[5, 4, 3, 3, 2, 2, 1, 1], [5, 4, 3, 3, 2, 2, 2], [5, 4, 3, 3, 3, 1, 1, 1], [5, 4, 3, 3, 3, 2, 1]]
theorem mpair8part3 : (mrows8part3.map (memoTwoSigns 21 u v)).sum = (70959641905152000, 28909483739136000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
