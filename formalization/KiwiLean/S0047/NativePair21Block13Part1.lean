import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows13part1 : List (List ℕ) := [[9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [9, 2, 2, 2, 1, 1, 1, 1, 1, 1], [9, 2, 2, 2, 2, 1, 1, 1, 1], [9, 2, 2, 2, 2, 2, 1, 1], [9, 2, 2, 2, 2, 2, 2], [9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], [9, 3, 2, 1, 1, 1, 1, 1, 1, 1], [9, 3, 2, 2, 1, 1, 1, 1, 1], [9, 3, 2, 2, 2, 1, 1, 1], [9, 3, 2, 2, 2, 2, 1], [9, 3, 3, 1, 1, 1, 1, 1, 1], [9, 3, 3, 2, 1, 1, 1, 1], [9, 3, 3, 2, 2, 1, 1], [9, 3, 3, 2, 2, 2], [9, 3, 3, 3, 1, 1, 1], [9, 3, 3, 3, 2, 1], [9, 3, 3, 3, 3]]
theorem pair13part1 : (rows13part1.map (portableTwoSigns 21 u v)).sum = (-2112316483140864000, -1640688291764121600) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
