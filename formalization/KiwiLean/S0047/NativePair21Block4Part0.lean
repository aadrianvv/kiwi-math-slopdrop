import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows4part0 : List (List ℕ) := [[3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]]
theorem pair4part0 : (rows4part0.map (portableTwoSigns 21 u v)).sum = (-5943397983082560000, 3403528538522112000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
