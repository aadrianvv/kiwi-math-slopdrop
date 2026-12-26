import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows12part4 : List (List ℕ) := [[8, 5, 3, 1, 1, 1, 1, 1], [8, 5, 3, 2, 1, 1, 1], [8, 5, 3, 2, 2, 1], [8, 5, 3, 3, 1, 1], [8, 5, 3, 3, 2], [8, 5, 4, 1, 1, 1, 1], [8, 5, 4, 2, 1, 1], [8, 5, 4, 2, 2], [8, 5, 4, 3, 1], [8, 5, 4, 4], [8, 5, 5, 1, 1, 1], [8, 5, 5, 2, 1], [8, 5, 5, 3], [8, 6, 1, 1, 1, 1, 1, 1, 1], [8, 6, 2, 1, 1, 1, 1, 1], [8, 6, 2, 2, 1, 1, 1], [8, 6, 2, 2, 2, 1], [8, 6, 3, 1, 1, 1, 1]]
theorem pair12part4 : (rows12part4.map (portableTwoSigns 21 u v)).sum = (262888578105753600, -2493048752267673600) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
