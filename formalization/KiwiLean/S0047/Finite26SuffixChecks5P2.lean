import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_5_6 : ((tab5.toList.drop 48).take 8).all good = true := by decide +kernel
theorem cert_5_7 : ((tab5.toList.drop 56).take 8).all good = true := by decide +kernel
theorem cert_5_8 : ((tab5.toList.drop 64).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
