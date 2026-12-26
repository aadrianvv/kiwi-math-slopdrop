import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows15part4 : List (List ℕ) := [[17, 1, 1, 1, 1], [17, 2, 1, 1], [17, 2, 2], [17, 3, 1], [17, 4], [18, 1, 1, 1], [18, 2, 1], [18, 3], [19, 1, 1], [19, 2], [20, 1], [21]]
theorem pair15part4 : (rows15part4.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
