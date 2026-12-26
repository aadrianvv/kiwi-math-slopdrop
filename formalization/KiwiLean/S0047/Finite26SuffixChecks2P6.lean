import KiwiLean.S0047.Finite26SuffixOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_2_18 : ((tab2.toList.drop 144).take 8).all good = true := by decide +kernel
theorem cert_2_19 : ((tab2.toList.drop 152).take 8).all good = true := by decide +kernel
theorem cert_2_20 : ((tab2.toList.drop 160).take 8).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
