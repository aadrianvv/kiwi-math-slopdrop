import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows7part0 : List (List ℕ) := [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], [4, 4, 3, 2, 2, 2, 1, 1, 1, 1], [4, 4, 3, 2, 2, 2, 2, 1, 1], [4, 4, 3, 2, 2, 2, 2, 2], [4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], [4, 4, 3, 3, 2, 1, 1, 1, 1, 1], [4, 4, 3, 3, 2, 2, 1, 1, 1], [4, 4, 3, 3, 2, 2, 2, 1], [4, 4, 3, 3, 3, 1, 1, 1, 1], [4, 4, 3, 3, 3, 2, 1, 1]]
theorem pair7part0 : (rows7part0.map (portableTwoSigns 21 u v)).sum = (-3186801272438784000, 3634898270395392000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
