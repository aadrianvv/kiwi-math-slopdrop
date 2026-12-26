import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_9_18 : ((tab9.toList.drop 144).take 8).all good = true := by decide +kernel
theorem cert_9_19 : ((tab9.toList.drop 152).take 8).all good = true := by decide +kernel
theorem cert_9_20 : ((tab9.toList.drop 160).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
