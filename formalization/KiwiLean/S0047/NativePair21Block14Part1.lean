import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows14part1 : List (List ℕ) := [[10, 5, 2, 1, 1, 1, 1], [10, 5, 2, 2, 1, 1], [10, 5, 2, 2, 2], [10, 5, 3, 1, 1, 1], [10, 5, 3, 2, 1], [10, 5, 3, 3], [10, 5, 4, 1, 1], [10, 5, 4, 2], [10, 5, 5, 1], [10, 6, 1, 1, 1, 1, 1], [10, 6, 2, 1, 1, 1], [10, 6, 2, 2, 1], [10, 6, 3, 1, 1], [10, 6, 3, 2], [10, 6, 4, 1], [10, 6, 5], [10, 7, 1, 1, 1, 1], [10, 7, 2, 1, 1]]
theorem pair14part1 : (rows14part1.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
