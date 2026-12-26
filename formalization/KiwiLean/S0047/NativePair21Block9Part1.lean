import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows9part1 : List (List ℕ) := [[5, 4, 4, 4, 2, 1, 1], [5, 4, 4, 4, 2, 2], [5, 4, 4, 4, 3, 1], [5, 4, 4, 4, 4], [5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1], [5, 5, 2, 2, 2, 1, 1, 1, 1, 1], [5, 5, 2, 2, 2, 2, 1, 1, 1], [5, 5, 2, 2, 2, 2, 2, 1], [5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1], [5, 5, 3, 2, 1, 1, 1, 1, 1, 1]]
theorem pair9part1 : (rows9part1.map (portableTwoSigns 21 u v)).sum = (34463425453201704960, 42457276909391984640) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
