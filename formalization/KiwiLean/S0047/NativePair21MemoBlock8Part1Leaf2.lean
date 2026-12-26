import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part1_leaf2 : List (List ℕ) := [[5, 3, 3, 3, 3, 1, 1, 1, 1], [5, 3, 3, 3, 3, 2, 1, 1], [5, 3, 3, 3, 3, 2, 2]]
theorem mpair8part1_leaf2 : (mrows8part1_leaf2.map (memoTwoSigns 21 u v)).sum = (21025079083008000, -15768809312256000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
