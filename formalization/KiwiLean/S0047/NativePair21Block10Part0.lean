import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows10part0 : List (List ℕ) := [[5, 5, 4, 4, 1, 1, 1], [5, 5, 4, 4, 2, 1], [5, 5, 4, 4, 3], [5, 5, 5, 1, 1, 1, 1, 1, 1], [5, 5, 5, 2, 1, 1, 1, 1], [5, 5, 5, 2, 2, 1, 1], [5, 5, 5, 2, 2, 2], [5, 5, 5, 3, 1, 1, 1], [5, 5, 5, 3, 2, 1], [5, 5, 5, 3, 3], [5, 5, 5, 4, 1, 1], [5, 5, 5, 4, 2], [5, 5, 5, 5, 1], [6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]]
theorem pair10part0 : (rows10part0.map (portableTwoSigns 21 u v)).sum = (-854301894583737600, 31400848339660800) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
