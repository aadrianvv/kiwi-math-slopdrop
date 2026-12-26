import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows12part0 : List (List ℕ) := [[7, 6, 3, 2, 2, 1], [7, 6, 3, 3, 1, 1], [7, 6, 3, 3, 2], [7, 6, 4, 1, 1, 1, 1], [7, 6, 4, 2, 1, 1], [7, 6, 4, 2, 2], [7, 6, 4, 3, 1], [7, 6, 4, 4], [7, 6, 5, 1, 1, 1], [7, 6, 5, 2, 1], [7, 6, 5, 3], [7, 6, 6, 1, 1], [7, 6, 6, 2], [7, 7, 1, 1, 1, 1, 1, 1, 1], [7, 7, 2, 1, 1, 1, 1, 1], [7, 7, 2, 2, 1, 1, 1], [7, 7, 2, 2, 2, 1], [7, 7, 3, 1, 1, 1, 1]]
theorem pair12part0 : (rows12part0.map (portableTwoSigns 21 u v)).sum = (1246862279190528000, 1786059013939200000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
