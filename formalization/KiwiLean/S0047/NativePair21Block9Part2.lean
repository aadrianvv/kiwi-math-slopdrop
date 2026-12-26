import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows9part2 : List (List ℕ) := [[5, 5, 3, 2, 2, 1, 1, 1, 1], [5, 5, 3, 2, 2, 2, 1, 1], [5, 5, 3, 2, 2, 2, 2], [5, 5, 3, 3, 1, 1, 1, 1, 1], [5, 5, 3, 3, 2, 1, 1, 1], [5, 5, 3, 3, 2, 2, 1], [5, 5, 3, 3, 3, 1, 1], [5, 5, 3, 3, 3, 2], [5, 5, 4, 1, 1, 1, 1, 1, 1, 1], [5, 5, 4, 2, 1, 1, 1, 1, 1], [5, 5, 4, 2, 2, 1, 1, 1], [5, 5, 4, 2, 2, 2, 1]]
theorem pair9part2 : (rows9part2.map (portableTwoSigns 21 u v)).sum = (-3310368665792348160, -4382107054135050240) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
