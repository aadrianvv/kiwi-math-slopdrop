import KiwiLean.S0047.Finite26RecursiveSourceOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_7_0 : ((tab7.toList.drop 0).take 3).all good = true := by decide +kernel

theorem cert_7_1 : ((tab7.toList.drop 3).take 3).all good = true := by decide +kernel

theorem cert_7_2 : ((tab7.toList.drop 6).take 3).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
