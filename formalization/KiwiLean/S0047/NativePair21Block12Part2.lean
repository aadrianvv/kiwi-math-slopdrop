import KiwiLean.S0047.NativePair21Data
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def rows12part2 : List (List ℕ) := [[8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], [8, 3, 2, 2, 1, 1, 1, 1, 1, 1], [8, 3, 2, 2, 2, 1, 1, 1, 1], [8, 3, 2, 2, 2, 2, 1, 1], [8, 3, 2, 2, 2, 2, 2], [8, 3, 3, 1, 1, 1, 1, 1, 1, 1], [8, 3, 3, 2, 1, 1, 1, 1, 1], [8, 3, 3, 2, 2, 1, 1, 1], [8, 3, 3, 2, 2, 2, 1], [8, 3, 3, 3, 1, 1, 1, 1], [8, 3, 3, 3, 2, 1, 1], [8, 3, 3, 3, 2, 2], [8, 3, 3, 3, 3, 1], [8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], [8, 4, 2, 1, 1, 1, 1, 1, 1, 1], [8, 4, 2, 2, 1, 1, 1, 1, 1], [8, 4, 2, 2, 2, 1, 1, 1], [8, 4, 2, 2, 2, 2, 1]]
theorem pair12part2 : (rows12part2.map (portableTwoSigns 21 u v)).sum = (-21858315169122432000, 9505846552954752000) := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
