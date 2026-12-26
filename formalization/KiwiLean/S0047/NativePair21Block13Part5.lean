import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows13part5 : List (List ℕ) := [[10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 2, 2, 1, 1, 1, 1, 1, 1, 1], [10, 2, 2, 2, 1, 1, 1, 1, 1], [10, 2, 2, 2, 2, 1, 1, 1], [10, 2, 2, 2, 2, 2, 1], [10, 3, 1, 1, 1, 1, 1, 1, 1, 1], [10, 3, 2, 1, 1, 1, 1, 1, 1], [10, 3, 2, 2, 1, 1, 1, 1], [10, 3, 2, 2, 2, 1, 1]]
theorem pair13part5 : (rows13part5.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
