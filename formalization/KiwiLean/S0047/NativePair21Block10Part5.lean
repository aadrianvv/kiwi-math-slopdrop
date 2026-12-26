import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows10part5 : List (List ℕ) := [[6, 5, 5, 1, 1, 1, 1, 1], [6, 5, 5, 2, 1, 1, 1], [6, 5, 5, 2, 2, 1], [6, 5, 5, 3, 1, 1], [6, 5, 5, 3, 2], [6, 5, 5, 4, 1], [6, 5, 5, 5], [6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 6, 2, 1, 1, 1, 1, 1, 1, 1], [6, 6, 2, 2, 1, 1, 1, 1, 1]]
theorem pair10part5 : (rows10part5.map (portableTwoSigns 21 u v)).sum = (3369695994970905600, 265971943498060800) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
