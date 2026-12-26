import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows11part2 : List (List ℕ) := [[7, 3, 2, 2, 2, 2, 2, 1], [7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], [7, 3, 3, 2, 1, 1, 1, 1, 1, 1], [7, 3, 3, 2, 2, 1, 1, 1, 1], [7, 3, 3, 2, 2, 2, 1, 1], [7, 3, 3, 2, 2, 2, 2], [7, 3, 3, 3, 1, 1, 1, 1, 1], [7, 3, 3, 3, 2, 1, 1, 1], [7, 3, 3, 3, 2, 2, 1], [7, 3, 3, 3, 3, 1, 1], [7, 3, 3, 3, 3, 2], [7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], [7, 4, 2, 2, 1, 1, 1, 1, 1, 1], [7, 4, 2, 2, 2, 1, 1, 1, 1], [7, 4, 2, 2, 2, 2, 1, 1], [7, 4, 2, 2, 2, 2, 2], [7, 4, 3, 1, 1, 1, 1, 1, 1, 1]]
theorem pair11part2 : (rows11part2.map (portableTwoSigns 21 u v)).sum = (55648526305839667200, 59245037716286822400) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
