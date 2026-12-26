import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part0_leaf2_leaf2 : List (List ℕ) := [[5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair8part0_leaf2_leaf2 : (mrows8part0_leaf2_leaf2.map (memoTwoSigns 21 u v)).sum = (1416275608380272640, 1405079753768570880) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
