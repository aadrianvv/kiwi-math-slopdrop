import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows11part4 : List (List ℕ) := [[7, 5, 2, 2, 1, 1, 1, 1, 1], [7, 5, 2, 2, 2, 1, 1, 1], [7, 5, 2, 2, 2, 2, 1], [7, 5, 3, 1, 1, 1, 1, 1, 1], [7, 5, 3, 2, 1, 1, 1, 1], [7, 5, 3, 2, 2, 1, 1], [7, 5, 3, 2, 2, 2], [7, 5, 3, 3, 1, 1, 1], [7, 5, 3, 3, 2, 1], [7, 5, 3, 3, 3], [7, 5, 4, 1, 1, 1, 1, 1], [7, 5, 4, 2, 1, 1, 1], [7, 5, 4, 2, 2, 1], [7, 5, 4, 3, 1, 1], [7, 5, 4, 3, 2], [7, 5, 4, 4, 1], [7, 5, 5, 1, 1, 1, 1], [7, 5, 5, 2, 1, 1]]
theorem pair11part4 : (rows11part4.map (portableTwoSigns 21 u v)).sum = (-4625554943045836800, 1706072533233868800) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
