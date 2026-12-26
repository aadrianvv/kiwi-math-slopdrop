import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows5part0 : List (List ℕ) := [[3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], [3, 3, 3, 3, 2, 2, 2, 1, 1, 1]]
theorem pair5part0 : (rows5part0.map (portableTwoSigns 21 u v)).sum = (-887488299105408000, -26821055124864000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
