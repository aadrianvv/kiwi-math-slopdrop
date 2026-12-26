import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows8part0_leaf2_leaf1 : List (List ℕ) := [[5, 3, 2, 2, 2, 2, 2, 2, 1]]
theorem mpair8part0_leaf2_leaf1 : (mrows8part0_leaf2_leaf1.map (memoTwoSigns 21 u v)).sum = (7656988859327808000, -5661248930745408000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
