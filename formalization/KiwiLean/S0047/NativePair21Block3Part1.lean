import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows3part1 : List (List ℕ) := [[3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]]
theorem pair3part1 : (rows3part1.map (portableTwoSigns 21 u v)).sum = (23107005556647012000, -20500030676921796000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
