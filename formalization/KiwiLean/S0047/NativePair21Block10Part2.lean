import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows10part2 : List (List ℕ) := [[6, 3, 3, 3, 2, 2, 2], [6, 3, 3, 3, 3, 1, 1, 1], [6, 3, 3, 3, 3, 2, 1], [6, 3, 3, 3, 3, 3], [6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], [6, 4, 2, 2, 2, 1, 1, 1, 1, 1], [6, 4, 2, 2, 2, 2, 1, 1, 1], [6, 4, 2, 2, 2, 2, 2, 1], [6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], [6, 4, 3, 2, 1, 1, 1, 1, 1, 1], [6, 4, 3, 2, 2, 1, 1, 1, 1], [6, 4, 3, 2, 2, 2, 1, 1], [6, 4, 3, 2, 2, 2, 2], [6, 4, 3, 3, 1, 1, 1, 1, 1], [6, 4, 3, 3, 2, 1, 1, 1], [6, 4, 3, 3, 2, 2, 1]]
theorem pair10part2 : (rows10part2.map (portableTwoSigns 21 u v)).sum = (-6885872965017446400, 6003185705175859200) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
