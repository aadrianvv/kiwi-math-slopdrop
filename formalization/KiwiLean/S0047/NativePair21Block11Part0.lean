import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows11part0 : List (List ℕ) := [[6, 6, 2, 2, 2, 1, 1, 1], [6, 6, 2, 2, 2, 2, 1], [6, 6, 3, 1, 1, 1, 1, 1, 1], [6, 6, 3, 2, 1, 1, 1, 1], [6, 6, 3, 2, 2, 1, 1], [6, 6, 3, 2, 2, 2], [6, 6, 3, 3, 1, 1, 1], [6, 6, 3, 3, 2, 1], [6, 6, 3, 3, 3], [6, 6, 4, 1, 1, 1, 1, 1], [6, 6, 4, 2, 1, 1, 1], [6, 6, 4, 2, 2, 1], [6, 6, 4, 3, 1, 1], [6, 6, 4, 3, 2], [6, 6, 4, 4, 1], [6, 6, 5, 1, 1, 1, 1], [6, 6, 5, 2, 1, 1], [6, 6, 5, 2, 2]]
theorem pair11part0 : (rows11part0.map (portableTwoSigns 21 u v)).sum = (589852023336576000, 1414757860483968000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
