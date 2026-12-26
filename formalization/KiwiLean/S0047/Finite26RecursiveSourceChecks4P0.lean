import KiwiLean.S0047.Finite26RecursiveSourceOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_4_0 : ((tab4.toList.drop 0).take 3).all good = true := by decide +kernel

theorem cert_4_1 : ((tab4.toList.drop 3).take 3).all good = true := by decide +kernel

theorem cert_4_2 : ((tab4.toList.drop 6).take 3).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
