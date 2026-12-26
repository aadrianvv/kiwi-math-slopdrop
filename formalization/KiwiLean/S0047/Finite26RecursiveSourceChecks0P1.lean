import KiwiLean.S0047.Finite26RecursiveSourceOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_0_3 : ((tab0.toList.drop 9).take 3).all good = true := by decide +kernel

theorem cert_0_4 : ((tab0.toList.drop 12).take 3).all good = true := by decide +kernel

theorem cert_0_5 : ((tab0.toList.drop 15).take 3).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
