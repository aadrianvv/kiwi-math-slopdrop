import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows13part4 : List (List ℕ) := [[9, 6, 4, 2], [9, 6, 5, 1], [9, 6, 6], [9, 7, 1, 1, 1, 1, 1], [9, 7, 2, 1, 1, 1], [9, 7, 2, 2, 1], [9, 7, 3, 1, 1], [9, 7, 3, 2], [9, 7, 4, 1], [9, 7, 5], [9, 8, 1, 1, 1, 1], [9, 8, 2, 1, 1], [9, 8, 2, 2], [9, 8, 3, 1], [9, 8, 4], [9, 9, 1, 1, 1], [9, 9, 2, 1], [9, 9, 3]]
theorem pair13part4 : (rows13part4.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
