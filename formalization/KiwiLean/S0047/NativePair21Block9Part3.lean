import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows9part3 : List (List ℕ) := [[5, 5, 4, 3, 1, 1, 1, 1], [5, 5, 4, 3, 2, 1, 1], [5, 5, 4, 3, 2, 2], [5, 5, 4, 3, 3, 1]]
theorem pair9part3 : (rows9part3.map (portableTwoSigns 21 u v)).sum = (113535427048243200, 283838567620608000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
