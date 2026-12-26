import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows4part1 : List (List ℕ) := [[3, 3, 2, 2, 2, 2, 2, 2, 2, 1], [3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem pair4part1 : (rows4part1.map (portableTwoSigns 21 u v)).sum = (4601130887729376000, -2478504841535923200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
