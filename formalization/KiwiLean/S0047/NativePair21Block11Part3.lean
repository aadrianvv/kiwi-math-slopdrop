import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows11part3 : List (List ℕ) := [[7, 4, 3, 2, 1, 1, 1, 1, 1], [7, 4, 3, 2, 2, 1, 1, 1], [7, 4, 3, 2, 2, 2, 1], [7, 4, 3, 3, 1, 1, 1, 1], [7, 4, 3, 3, 2, 1, 1], [7, 4, 3, 3, 2, 2], [7, 4, 3, 3, 3, 1], [7, 4, 4, 1, 1, 1, 1, 1, 1], [7, 4, 4, 2, 1, 1, 1, 1], [7, 4, 4, 2, 2, 1, 1], [7, 4, 4, 2, 2, 2], [7, 4, 4, 3, 1, 1, 1], [7, 4, 4, 3, 2, 1], [7, 4, 4, 3, 3], [7, 4, 4, 4, 1, 1], [7, 4, 4, 4, 2], [7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 5, 2, 1, 1, 1, 1, 1, 1, 1]]
theorem pair11part3 : (rows11part3.map (portableTwoSigns 21 u v)).sum = (-12415105383974092800, 7314780555655372800) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
