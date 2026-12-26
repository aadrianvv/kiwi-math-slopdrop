import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows15part2 : List (List ℕ) := [[13, 6, 2], [13, 7, 1], [13, 8], [14, 1, 1, 1, 1, 1, 1, 1], [14, 2, 1, 1, 1, 1, 1], [14, 2, 2, 1, 1, 1], [14, 2, 2, 2, 1], [14, 3, 1, 1, 1, 1], [14, 3, 2, 1, 1], [14, 3, 2, 2], [14, 3, 3, 1], [14, 4, 1, 1, 1], [14, 4, 2, 1], [14, 4, 3], [14, 5, 1, 1], [14, 5, 2], [14, 6, 1], [14, 7]]
theorem pair15part2 : (rows15part2.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
