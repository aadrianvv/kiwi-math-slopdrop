import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows14part3 : List (List ℕ) := [[11, 3, 2, 2, 2, 1], [11, 3, 3, 1, 1, 1, 1], [11, 3, 3, 2, 1, 1], [11, 3, 3, 2, 2], [11, 3, 3, 3, 1], [11, 4, 1, 1, 1, 1, 1, 1], [11, 4, 2, 1, 1, 1, 1], [11, 4, 2, 2, 1, 1], [11, 4, 2, 2, 2], [11, 4, 3, 1, 1, 1], [11, 4, 3, 2, 1], [11, 4, 3, 3], [11, 4, 4, 1, 1], [11, 4, 4, 2], [11, 5, 1, 1, 1, 1, 1], [11, 5, 2, 1, 1, 1], [11, 5, 2, 2, 1], [11, 5, 3, 1, 1]]
theorem pair14part3 : (rows14part3.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
