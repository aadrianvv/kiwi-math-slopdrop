import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows5part1 : List (List ℕ) := [[3, 3, 3, 3, 2, 2, 2, 2, 1], [3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], [3, 3, 3, 3, 3, 2, 1, 1, 1, 1], [3, 3, 3, 3, 3, 2, 2, 1, 1]]
theorem pair5part1 : (rows5part1.map (portableTwoSigns 21 u v)).sum = (120729946296960000, -189718487038080000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
