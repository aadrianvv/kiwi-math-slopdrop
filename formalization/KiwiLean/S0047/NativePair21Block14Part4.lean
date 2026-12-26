import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows14part4 : List (List ℕ) := [[11, 5, 3, 2], [11, 5, 4, 1], [11, 5, 5], [11, 6, 1, 1, 1, 1], [11, 6, 2, 1, 1], [11, 6, 2, 2], [11, 6, 3, 1], [11, 6, 4], [11, 7, 1, 1, 1], [11, 7, 2, 1], [11, 7, 3], [11, 8, 1, 1], [11, 8, 2], [11, 9, 1], [11, 10], [12, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12, 2, 1, 1, 1, 1, 1, 1, 1], [12, 2, 2, 1, 1, 1, 1, 1]]
theorem pair14part4 : (rows14part4.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
