import KiwiLean.S0047.Finite26RecursiveSourcePilot
import KiwiLean.S0047.Finite26RecursiveSourceChecks0P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks0P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks0P2
import KiwiLean.S0047.Finite26RecursiveSourceChecks0P3

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val0 : tab0.toList.all good = true := by
  have h : tab0.toList = ((tab0.toList.drop 0).take 3) ++ ((tab0.toList.drop 3).take 3) ++ ((tab0.toList.drop 6).take 3) ++ ((tab0.toList.drop 9).take 3) ++ ((tab0.toList.drop 12).take 3) ++ ((tab0.toList.drop 15).take 3) ++ ((tab0.toList.drop 18).take 1) ++ ((tab0.toList.drop 19).take 2) ++ ((tab0.toList.drop 21).take 3) ++ ((tab0.toList.drop 24).take 1) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_0_0,cert_0_1,cert_0_2,cert_0_3,cert_0_4,cert_0_5,cert_0_6,cert_0_7,cert_0_8,cert_0_9,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
