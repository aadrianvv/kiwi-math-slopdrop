import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows11part1 : List (List ℕ) := [[6, 6, 5, 3, 1], [6, 6, 5, 4], [6, 6, 6, 1, 1, 1], [6, 6, 6, 2, 1], [6, 6, 6, 3], [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [7, 2, 2, 2, 2, 2, 1, 1, 1, 1], [7, 2, 2, 2, 2, 2, 2, 1, 1], [7, 2, 2, 2, 2, 2, 2, 2], [7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], [7, 3, 2, 2, 2, 1, 1, 1, 1, 1], [7, 3, 2, 2, 2, 2, 1, 1, 1]]
theorem pair11part1 : (rows11part1.map (portableTwoSigns 21 u v)).sum = (1216289940987285964800, 1175707606881833625600) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
