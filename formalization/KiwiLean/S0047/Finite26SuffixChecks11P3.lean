import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_11_9 : ((tab11.toList.drop 72).take 8).all good = true := by decide +kernel
theorem cert_11_10 : ((tab11.toList.drop 80).take 8).all good = true := by decide +kernel
theorem cert_11_11 : ((tab11.toList.drop 88).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
