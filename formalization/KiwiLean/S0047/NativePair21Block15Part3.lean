import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows15part3 : List (List ℕ) := [[15, 1, 1, 1, 1, 1, 1], [15, 2, 1, 1, 1, 1], [15, 2, 2, 1, 1], [15, 2, 2, 2], [15, 3, 1, 1, 1], [15, 3, 2, 1], [15, 3, 3], [15, 4, 1, 1], [15, 4, 2], [15, 5, 1], [15, 6], [16, 1, 1, 1, 1, 1], [16, 2, 1, 1, 1], [16, 2, 2, 1], [16, 3, 1, 1], [16, 3, 2], [16, 4, 1], [16, 5]]
theorem pair15part3 : (rows15part3.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
