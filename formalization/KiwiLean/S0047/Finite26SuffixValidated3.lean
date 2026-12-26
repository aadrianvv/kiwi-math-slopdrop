import KiwiLean.S0047.Finite26SuffixChecks3P0
import KiwiLean.S0047.Finite26SuffixChecks3P1
import KiwiLean.S0047.Finite26SuffixChecks3P2
import KiwiLean.S0047.Finite26SuffixChecks3P3
import KiwiLean.S0047.Finite26SuffixChecks3P4
import KiwiLean.S0047.Finite26SuffixChecks3P5
import KiwiLean.S0047.Finite26SuffixChecks3P6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid3 : tab3.toList.all good = true := by
  have h : tab3.toList = ((tab3.toList.drop 0).take 8) ++ ((tab3.toList.drop 8).take 8) ++ ((tab3.toList.drop 16).take 8) ++ ((tab3.toList.drop 24).take 8) ++ ((tab3.toList.drop 32).take 8) ++ ((tab3.toList.drop 40).take 8) ++ ((tab3.toList.drop 48).take 8) ++ ((tab3.toList.drop 56).take 8) ++ ((tab3.toList.drop 64).take 8) ++ ((tab3.toList.drop 72).take 8) ++ ((tab3.toList.drop 80).take 8) ++ ((tab3.toList.drop 88).take 8) ++ ((tab3.toList.drop 96).take 8) ++ ((tab3.toList.drop 104).take 8) ++ ((tab3.toList.drop 112).take 8) ++ ((tab3.toList.drop 120).take 8) ++ ((tab3.toList.drop 128).take 8) ++ ((tab3.toList.drop 136).take 8) ++ ((tab3.toList.drop 144).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_3_0,cert_3_1,cert_3_2,cert_3_3,cert_3_4,cert_3_5,cert_3_6,cert_3_7,cert_3_8,cert_3_9,cert_3_10,cert_3_11,cert_3_12,cert_3_13,cert_3_14,cert_3_15,cert_3_16,cert_3_17,cert_3_18,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
