import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows12part3 : List (List ℕ) := [[8, 4, 3, 1, 1, 1, 1, 1, 1], [8, 4, 3, 2, 1, 1, 1, 1], [8, 4, 3, 2, 2, 1, 1], [8, 4, 3, 2, 2, 2], [8, 4, 3, 3, 1, 1, 1], [8, 4, 3, 3, 2, 1], [8, 4, 3, 3, 3], [8, 4, 4, 1, 1, 1, 1, 1], [8, 4, 4, 2, 1, 1, 1], [8, 4, 4, 2, 2, 1], [8, 4, 4, 3, 1, 1], [8, 4, 4, 3, 2], [8, 4, 4, 4, 1], [8, 5, 1, 1, 1, 1, 1, 1, 1, 1], [8, 5, 2, 1, 1, 1, 1, 1, 1], [8, 5, 2, 2, 1, 1, 1, 1], [8, 5, 2, 2, 2, 1, 1], [8, 5, 2, 2, 2, 2]]
theorem pair12part3 : (rows12part3.map (portableTwoSigns 21 u v)).sum = (13211502662040883200, -7652997379470643200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
