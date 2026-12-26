import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows15part0 : List (List ℕ) := [[12, 4, 2, 1, 1, 1], [12, 4, 2, 2, 1], [12, 4, 3, 1, 1], [12, 4, 3, 2], [12, 4, 4, 1], [12, 5, 1, 1, 1, 1], [12, 5, 2, 1, 1], [12, 5, 2, 2], [12, 5, 3, 1], [12, 5, 4], [12, 6, 1, 1, 1], [12, 6, 2, 1], [12, 6, 3], [12, 7, 1, 1], [12, 7, 2], [12, 8, 1], [12, 9], [13, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem pair15part0 : (rows15part0.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
