import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_12_15 : ((tab12.toList.drop 120).take 8).all good = true := by decide +kernel
theorem cert_12_16 : ((tab12.toList.drop 128).take 8).all good = true := by decide +kernel
theorem cert_12_17 : ((tab12.toList.drop 136).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
