import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows4part2 : List (List ℕ) := [[3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], [3, 3, 3, 2, 2, 2, 2, 2, 1, 1], [3, 3, 3, 2, 2, 2, 2, 2, 2]]
theorem pair4part2 : (rows4part2.map (portableTwoSigns 21 u v)).sum = (537125067198720000, -763801701062400000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
