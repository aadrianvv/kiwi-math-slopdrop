import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_7_6 : ((tab7.toList.drop 48).take 8).all good = true := by decide +kernel
theorem cert_7_7 : ((tab7.toList.drop 56).take 8).all good = true := by decide +kernel
theorem cert_7_8 : ((tab7.toList.drop 64).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
