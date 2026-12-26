import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows14part0 : List (List ℕ) := [[10, 3, 2, 2, 2, 2], [10, 3, 3, 1, 1, 1, 1, 1], [10, 3, 3, 2, 1, 1, 1], [10, 3, 3, 2, 2, 1], [10, 3, 3, 3, 1, 1], [10, 3, 3, 3, 2], [10, 4, 1, 1, 1, 1, 1, 1, 1], [10, 4, 2, 1, 1, 1, 1, 1], [10, 4, 2, 2, 1, 1, 1], [10, 4, 2, 2, 2, 1], [10, 4, 3, 1, 1, 1, 1], [10, 4, 3, 2, 1, 1], [10, 4, 3, 2, 2], [10, 4, 3, 3, 1], [10, 4, 4, 1, 1, 1], [10, 4, 4, 2, 1], [10, 4, 4, 3], [10, 5, 1, 1, 1, 1, 1, 1]]
theorem pair14part0 : (rows14part0.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
