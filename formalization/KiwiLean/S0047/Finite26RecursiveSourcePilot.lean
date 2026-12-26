import KiwiLean.S0047.Finite26RecursiveSourceOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem bounded_pilot : ((tab0.toList.drop 18).take 1).all good = true := by decide +kernel

#print axioms bounded_pilot

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
