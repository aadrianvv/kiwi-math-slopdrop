import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows9part0 : List (List ℕ) := [[5, 4, 3, 3, 3, 3], [5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], [5, 4, 4, 2, 1, 1, 1, 1, 1, 1], [5, 4, 4, 2, 2, 1, 1, 1, 1], [5, 4, 4, 2, 2, 2, 1, 1], [5, 4, 4, 2, 2, 2, 2], [5, 4, 4, 3, 1, 1, 1, 1, 1], [5, 4, 4, 3, 2, 1, 1, 1], [5, 4, 4, 3, 2, 2, 1], [5, 4, 4, 3, 3, 1, 1], [5, 4, 4, 3, 3, 2], [5, 4, 4, 4, 1, 1, 1, 1]]
theorem pair9part0 : (rows9part0.map (portableTwoSigns 21 u v)).sum = (37524472348614451200, 44023399382740377600) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
