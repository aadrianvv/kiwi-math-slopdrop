import KiwiLean.S0047.NativePair21MemoData
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def mrows6part0_leaf1 : List (List ℕ) := [[4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]]
theorem mpair6part0_leaf1 : (mrows6part0_leaf1.map (memoTwoSigns 21 u v)).sum = (56814689528626629600, -60264373512798655200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
