import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows12part5 : List (List ℕ) := [[8, 6, 3, 2, 1, 1], [8, 6, 3, 2, 2], [8, 6, 3, 3, 1], [8, 6, 4, 1, 1, 1], [8, 6, 4, 2, 1], [8, 6, 4, 3], [8, 6, 5, 1, 1], [8, 6, 5, 2], [8, 6, 6, 1], [8, 7, 1, 1, 1, 1, 1, 1]]
theorem pair12part5 : (rows12part5.map (portableTwoSigns 21 u v)).sum = (1081289781411840000, -625120654878720000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
