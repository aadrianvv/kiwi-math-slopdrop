import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows3part2 : List (List ℕ) := [[3, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem pair3part2 : (rows3part2.map (portableTwoSigns 21 u v)).sum = (-5430042874855478880, 24897433249815366240) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
