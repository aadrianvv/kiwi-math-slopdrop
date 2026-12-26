import KiwiLean.S0047.Finite26SuffixChecks7P0
import KiwiLean.S0047.Finite26SuffixChecks7P1
import KiwiLean.S0047.Finite26SuffixChecks7P2
import KiwiLean.S0047.Finite26SuffixChecks7P3
import KiwiLean.S0047.Finite26SuffixChecks7P4
import KiwiLean.S0047.Finite26SuffixChecks7P5
import KiwiLean.S0047.Finite26SuffixChecks7P6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid7 : tab7.toList.all good = true := by
  have h : tab7.toList = ((tab7.toList.drop 0).take 8) ++ ((tab7.toList.drop 8).take 8) ++ ((tab7.toList.drop 16).take 8) ++ ((tab7.toList.drop 24).take 8) ++ ((tab7.toList.drop 32).take 8) ++ ((tab7.toList.drop 40).take 8) ++ ((tab7.toList.drop 48).take 8) ++ ((tab7.toList.drop 56).take 8) ++ ((tab7.toList.drop 64).take 8) ++ ((tab7.toList.drop 72).take 8) ++ ((tab7.toList.drop 80).take 8) ++ ((tab7.toList.drop 88).take 8) ++ ((tab7.toList.drop 96).take 8) ++ ((tab7.toList.drop 104).take 8) ++ ((tab7.toList.drop 112).take 8) ++ ((tab7.toList.drop 120).take 8) ++ ((tab7.toList.drop 128).take 8) ++ ((tab7.toList.drop 136).take 8) ++ ((tab7.toList.drop 144).take 8) ++ ((tab7.toList.drop 152).take 8) ++ ((tab7.toList.drop 160).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_7_0,cert_7_1,cert_7_2,cert_7_3,cert_7_4,cert_7_5,cert_7_6,cert_7_7,cert_7_8,cert_7_9,cert_7_10,cert_7_11,cert_7_12,cert_7_13,cert_7_14,cert_7_15,cert_7_16,cert_7_17,cert_7_18,cert_7_19,cert_7_20,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
