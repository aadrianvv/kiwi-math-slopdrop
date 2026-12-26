import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_12_12 : ((tab12.toList.drop 96).take 8).all good = true := by decide +kernel
theorem cert_12_13 : ((tab12.toList.drop 104).take 8).all good = true := by decide +kernel
theorem cert_12_14 : ((tab12.toList.drop 112).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
