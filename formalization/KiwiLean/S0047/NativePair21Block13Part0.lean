import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows13part0 : List (List ℕ) := [[8, 7, 2, 1, 1, 1, 1], [8, 7, 2, 2, 1, 1], [8, 7, 2, 2, 2], [8, 7, 3, 1, 1, 1], [8, 7, 3, 2, 1], [8, 7, 3, 3], [8, 7, 4, 1, 1], [8, 7, 4, 2], [8, 7, 5, 1], [8, 7, 6], [8, 8, 1, 1, 1, 1, 1], [8, 8, 2, 1, 1, 1], [8, 8, 2, 2, 1], [8, 8, 3, 1, 1], [8, 8, 3, 2], [8, 8, 4, 1], [8, 8, 5], [9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
theorem pair13part0 : (rows13part0.map (portableTwoSigns 21 u v)).sum = (1341897513884928000, 1395370672606310400) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
