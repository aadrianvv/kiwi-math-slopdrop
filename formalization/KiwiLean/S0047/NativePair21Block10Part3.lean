import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows10part3 : List (List ℕ) := [[6, 4, 3, 3, 3, 1, 1], [6, 4, 3, 3, 3, 2], [6, 4, 4, 1, 1, 1, 1, 1, 1, 1], [6, 4, 4, 2, 1, 1, 1, 1, 1], [6, 4, 4, 2, 2, 1, 1, 1], [6, 4, 4, 2, 2, 2, 1], [6, 4, 4, 3, 1, 1, 1, 1], [6, 4, 4, 3, 2, 1, 1], [6, 4, 4, 3, 2, 2], [6, 4, 4, 3, 3, 1], [6, 4, 4, 4, 1, 1, 1], [6, 4, 4, 4, 2, 1], [6, 4, 4, 4, 3], [6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1], [6, 5, 2, 2, 1, 1, 1, 1, 1, 1], [6, 5, 2, 2, 2, 1, 1, 1, 1], [6, 5, 2, 2, 2, 2, 1, 1]]
theorem pair10part3 : (rows10part3.map (portableTwoSigns 21 u v)).sum = (2440504826952192000, -9365321119253299200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
