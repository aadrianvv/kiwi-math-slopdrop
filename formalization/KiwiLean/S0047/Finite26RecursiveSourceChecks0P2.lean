import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26RecursiveSourcePilot

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cert_0_6 : ((tab0.toList.drop 18).take 1).all good = true := bounded_pilot

theorem cert_0_7 : ((tab0.toList.drop 19).take 2).all good = true := by decide +kernel

theorem cert_0_8 : ((tab0.toList.drop 21).take 3).all good = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
