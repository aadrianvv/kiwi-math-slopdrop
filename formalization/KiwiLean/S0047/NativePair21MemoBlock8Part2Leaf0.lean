import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part2_leaf0 : List (List ℕ) := [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], [5, 4, 2, 2, 2, 2, 1, 1, 1, 1]]
theorem mpair8part2_leaf0 : (mrows8part2_leaf0.map (memoTwoSigns 21 u v)).sum = (-11546147447138304000, -12735566206691328000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
