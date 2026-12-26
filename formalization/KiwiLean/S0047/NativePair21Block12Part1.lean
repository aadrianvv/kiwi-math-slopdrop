import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows12part1 : List (List ℕ) := [[7, 7, 3, 2, 1, 1], [7, 7, 3, 2, 2], [7, 7, 3, 3, 1], [7, 7, 4, 1, 1, 1], [7, 7, 4, 2, 1], [7, 7, 4, 3], [7, 7, 5, 1, 1], [7, 7, 5, 2], [7, 7, 6, 1], [7, 7, 7], [8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [8, 2, 2, 2, 2, 1, 1, 1, 1, 1], [8, 2, 2, 2, 2, 2, 1, 1, 1], [8, 2, 2, 2, 2, 2, 2, 1], [8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem pair12part1 : (rows12part1.map (portableTwoSigns 21 u v)).sum = (-389483409202644556800, -420862004212428979200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
