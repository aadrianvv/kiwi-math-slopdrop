import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_14_12 : ((tab14.toList.drop 96).take 8).all good = true := by decide +kernel
theorem cert_14_13 : ((tab14.toList.drop 104).take 8).all good = true := by decide +kernel
theorem cert_14_14 : ((tab14.toList.drop 112).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
