import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows15part1 : List (List ℕ) := [[13, 2, 1, 1, 1, 1, 1, 1], [13, 2, 2, 1, 1, 1, 1], [13, 2, 2, 2, 1, 1], [13, 2, 2, 2, 2], [13, 3, 1, 1, 1, 1, 1], [13, 3, 2, 1, 1, 1], [13, 3, 2, 2, 1], [13, 3, 3, 1, 1], [13, 3, 3, 2], [13, 4, 1, 1, 1, 1], [13, 4, 2, 1, 1], [13, 4, 2, 2], [13, 4, 3, 1], [13, 4, 4], [13, 5, 1, 1, 1], [13, 5, 2, 1], [13, 5, 3], [13, 6, 1, 1]]
theorem pair15part1 : (rows15part1.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
