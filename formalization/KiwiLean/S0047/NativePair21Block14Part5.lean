import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows14part5 : List (List ℕ) := [[12, 2, 2, 2, 1, 1, 1], [12, 2, 2, 2, 2, 1], [12, 3, 1, 1, 1, 1, 1, 1], [12, 3, 2, 1, 1, 1, 1], [12, 3, 2, 2, 1, 1], [12, 3, 2, 2, 2], [12, 3, 3, 1, 1, 1], [12, 3, 3, 2, 1], [12, 3, 3, 3], [12, 4, 1, 1, 1, 1, 1]]
theorem pair14part5 : (rows14part5.map (portableTwoSigns 21 u v)).sum = (0, 0) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
