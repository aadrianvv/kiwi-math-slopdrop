import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows13part2 : List (List ℕ) := [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1], [9, 4, 2, 1, 1, 1, 1, 1, 1], [9, 4, 2, 2, 1, 1, 1, 1], [9, 4, 2, 2, 2, 1, 1], [9, 4, 2, 2, 2, 2], [9, 4, 3, 1, 1, 1, 1, 1], [9, 4, 3, 2, 1, 1, 1], [9, 4, 3, 2, 2, 1], [9, 4, 3, 3, 1, 1], [9, 4, 3, 3, 2], [9, 4, 4, 1, 1, 1, 1], [9, 4, 4, 2, 1, 1], [9, 4, 4, 2, 2], [9, 4, 4, 3, 1], [9, 4, 4, 4], [9, 5, 1, 1, 1, 1, 1, 1, 1], [9, 5, 2, 1, 1, 1, 1, 1], [9, 5, 2, 2, 1, 1, 1]]
theorem pair13part2 : (rows13part2.map (portableTwoSigns 21 u v)).sum = (2196369868492800000, -2043637686868377600) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
