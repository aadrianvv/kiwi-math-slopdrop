import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows14part2 : List (List ℕ) := [[10, 7, 2, 2], [10, 7, 3, 1], [10, 7, 4], [10, 8, 1, 1, 1], [10, 8, 2, 1], [10, 8, 3], [10, 9, 1, 1], [10, 9, 2], [10, 10, 1], [11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 2, 1, 1, 1, 1, 1, 1, 1, 1], [11, 2, 2, 1, 1, 1, 1, 1, 1], [11, 2, 2, 2, 1, 1, 1, 1], [11, 2, 2, 2, 2, 1, 1], [11, 2, 2, 2, 2, 2], [11, 3, 1, 1, 1, 1, 1, 1, 1], [11, 3, 2, 1, 1, 1, 1, 1], [11, 3, 2, 2, 1, 1, 1]]
theorem pair14part2 : (rows14part2.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
