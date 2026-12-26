import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows13part3 : List (List ℕ) := [[9, 5, 2, 2, 2, 1], [9, 5, 3, 1, 1, 1, 1], [9, 5, 3, 2, 1, 1], [9, 5, 3, 2, 2], [9, 5, 3, 3, 1], [9, 5, 4, 1, 1, 1], [9, 5, 4, 2, 1], [9, 5, 4, 3], [9, 5, 5, 1, 1], [9, 5, 5, 2], [9, 6, 1, 1, 1, 1, 1, 1], [9, 6, 2, 1, 1, 1, 1], [9, 6, 2, 2, 1, 1], [9, 6, 2, 2, 2], [9, 6, 3, 1, 1, 1], [9, 6, 3, 2, 1], [9, 6, 3, 3], [9, 6, 4, 1, 1]]
theorem pair13part3 : (rows13part3.map (portableTwoSigns 21 u v)).sum = (-1324579982229504000, 2441011681537228800) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
