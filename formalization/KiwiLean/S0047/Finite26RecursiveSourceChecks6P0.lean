import KiwiLean.S0047.Finite26RecursiveSourceOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_6_0 : ((tab6.toList.drop 0).take 3).all good = true := by decide +kernel

theorem cert_6_1 : ((tab6.toList.drop 3).take 3).all good = true := by decide +kernel

theorem cert_6_2 : ((tab6.toList.drop 6).take 3).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
