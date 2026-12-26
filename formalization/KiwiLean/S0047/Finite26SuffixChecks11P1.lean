import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_11_3 : ((tab11.toList.drop 24).take 8).all good = true := by decide +kernel
theorem cert_11_4 : ((tab11.toList.drop 32).take 8).all good = true := by decide +kernel
theorem cert_11_5 : ((tab11.toList.drop 40).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
