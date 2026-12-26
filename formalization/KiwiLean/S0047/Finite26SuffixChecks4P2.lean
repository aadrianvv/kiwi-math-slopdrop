import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_4_6 : ((tab4.toList.drop 48).take 8).all good = true := by decide +kernel
theorem cert_4_7 : ((tab4.toList.drop 56).take 8).all good = true := by decide +kernel
theorem cert_4_8 : ((tab4.toList.drop 64).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
