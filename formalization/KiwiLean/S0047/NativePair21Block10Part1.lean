import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows10part1 : List (List ℕ) := [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [6, 2, 2, 2, 2, 2, 2, 1, 1, 1], [6, 2, 2, 2, 2, 2, 2, 2, 1], [6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [6, 3, 2, 2, 2, 2, 1, 1, 1, 1], [6, 3, 2, 2, 2, 2, 2, 1, 1], [6, 3, 2, 2, 2, 2, 2, 2], [6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [6, 3, 3, 2, 2, 1, 1, 1, 1, 1], [6, 3, 3, 2, 2, 2, 1, 1, 1], [6, 3, 3, 2, 2, 2, 2, 1], [6, 3, 3, 3, 1, 1, 1, 1, 1, 1], [6, 3, 3, 3, 2, 1, 1, 1, 1], [6, 3, 3, 3, 2, 2, 1, 1]]
theorem pair10part1 : (rows10part1.map (portableTwoSigns 21 u v)).sum = (-3675276512395488000, 2644936176250368000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
