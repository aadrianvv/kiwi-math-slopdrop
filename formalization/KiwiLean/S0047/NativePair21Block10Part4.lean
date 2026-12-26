import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows10part4 : List (List ℕ) := [[6, 5, 2, 2, 2, 2, 2], [6, 5, 3, 1, 1, 1, 1, 1, 1, 1], [6, 5, 3, 2, 1, 1, 1, 1, 1], [6, 5, 3, 2, 2, 1, 1, 1], [6, 5, 3, 2, 2, 2, 1], [6, 5, 3, 3, 1, 1, 1, 1], [6, 5, 3, 3, 2, 1, 1], [6, 5, 3, 3, 2, 2], [6, 5, 3, 3, 3, 1], [6, 5, 4, 1, 1, 1, 1, 1, 1], [6, 5, 4, 2, 1, 1, 1, 1], [6, 5, 4, 2, 2, 1, 1], [6, 5, 4, 2, 2, 2], [6, 5, 4, 3, 1, 1, 1], [6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 3], [6, 5, 4, 4, 1, 1], [6, 5, 4, 4, 2]]
theorem pair10part4 : (rows10part4.map (portableTwoSigns 21 u v)).sum = (-1142450234672947200, 3829455341481369600) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
