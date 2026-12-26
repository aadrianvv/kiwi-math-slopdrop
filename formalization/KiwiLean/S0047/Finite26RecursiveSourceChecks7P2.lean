import KiwiLean.S0047.Finite26RecursiveSourceOracle

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_7_6 : ((tab7.toList.drop 18).take 2).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
