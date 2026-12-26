import KiwiLean.S0047.Finite26SuffixChecks0P0
import KiwiLean.S0047.Finite26SuffixChecks0P1
import KiwiLean.S0047.Finite26SuffixChecks0P2
import KiwiLean.S0047.Finite26SuffixChecks0P3
import KiwiLean.S0047.Finite26SuffixChecks0P4
import KiwiLean.S0047.Finite26SuffixChecks0P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid0 : tab0.toList.all good = true := by
  have h : tab0.toList = ((tab0.toList.drop 0).take 8) ++ ((tab0.toList.drop 8).take 8) ++ ((tab0.toList.drop 16).take 8) ++ ((tab0.toList.drop 24).take 8) ++ ((tab0.toList.drop 32).take 8) ++ ((tab0.toList.drop 40).take 8) ++ ((tab0.toList.drop 48).take 8) ++ ((tab0.toList.drop 56).take 8) ++ ((tab0.toList.drop 64).take 8) ++ ((tab0.toList.drop 72).take 8) ++ ((tab0.toList.drop 80).take 8) ++ ((tab0.toList.drop 88).take 8) ++ ((tab0.toList.drop 96).take 8) ++ ((tab0.toList.drop 104).take 8) ++ ((tab0.toList.drop 112).take 8) ++ ((tab0.toList.drop 120).take 8) ++ ((tab0.toList.drop 128).take 8) ++ ((tab0.toList.drop 136).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_0_0,cert_0_1,cert_0_2,cert_0_3,cert_0_4,cert_0_5,cert_0_6,cert_0_7,cert_0_8,cert_0_9,cert_0_10,cert_0_11,cert_0_12,cert_0_13,cert_0_14,cert_0_15,cert_0_16,cert_0_17,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
