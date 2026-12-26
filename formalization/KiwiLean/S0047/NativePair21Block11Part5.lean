import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows11part5 : List (List ℕ) := [[7, 5, 5, 2, 2], [7, 5, 5, 3, 1], [7, 5, 5, 4], [7, 6, 1, 1, 1, 1, 1, 1, 1, 1], [7, 6, 2, 1, 1, 1, 1, 1, 1], [7, 6, 2, 2, 1, 1, 1, 1], [7, 6, 2, 2, 2, 1, 1], [7, 6, 2, 2, 2, 2], [7, 6, 3, 1, 1, 1, 1, 1], [7, 6, 3, 2, 1, 1, 1]]
theorem pair11part5 : (rows11part5.map (portableTwoSigns 21 u v)).sum = (-37362423696998400, -4646456660695449600) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
