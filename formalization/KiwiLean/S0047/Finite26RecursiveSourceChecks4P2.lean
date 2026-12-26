import KiwiLean.S0047.Finite26RecursiveSourceOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_4_6 : ((tab4.toList.drop 18).take 3).all good = true := by decide +kernel

theorem cert_4_7 : ((tab4.toList.drop 21).take 3).all good = true := by decide +kernel

theorem cert_4_8 : ((tab4.toList.drop 24).take 3).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
