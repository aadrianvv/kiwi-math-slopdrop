import KiwiLean.S0047.Finite26SuffixChecks1P0
import KiwiLean.S0047.Finite26SuffixChecks1P1
import KiwiLean.S0047.Finite26SuffixChecks1P2
import KiwiLean.S0047.Finite26SuffixChecks1P3
import KiwiLean.S0047.Finite26SuffixChecks1P4
import KiwiLean.S0047.Finite26SuffixChecks1P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid1 : tab1.toList.all good = true := by
  have h : tab1.toList = ((tab1.toList.drop 0).take 8) ++ ((tab1.toList.drop 8).take 8) ++ ((tab1.toList.drop 16).take 8) ++ ((tab1.toList.drop 24).take 8) ++ ((tab1.toList.drop 32).take 8) ++ ((tab1.toList.drop 40).take 8) ++ ((tab1.toList.drop 48).take 8) ++ ((tab1.toList.drop 56).take 8) ++ ((tab1.toList.drop 64).take 8) ++ ((tab1.toList.drop 72).take 8) ++ ((tab1.toList.drop 80).take 8) ++ ((tab1.toList.drop 88).take 8) ++ ((tab1.toList.drop 96).take 8) ++ ((tab1.toList.drop 104).take 8) ++ ((tab1.toList.drop 112).take 8) ++ ((tab1.toList.drop 120).take 8) ++ ((tab1.toList.drop 128).take 8) ++ ((tab1.toList.drop 136).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_1_0,cert_1_1,cert_1_2,cert_1_3,cert_1_4,cert_1_5,cert_1_6,cert_1_7,cert_1_8,cert_1_9,cert_1_10,cert_1_11,cert_1_12,cert_1_13,cert_1_14,cert_1_15,cert_1_16,cert_1_17,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
