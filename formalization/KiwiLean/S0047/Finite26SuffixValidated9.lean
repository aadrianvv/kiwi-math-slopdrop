import KiwiLean.S0047.Finite26SuffixChecks9P0
import KiwiLean.S0047.Finite26SuffixChecks9P1
import KiwiLean.S0047.Finite26SuffixChecks9P2
import KiwiLean.S0047.Finite26SuffixChecks9P3
import KiwiLean.S0047.Finite26SuffixChecks9P4
import KiwiLean.S0047.Finite26SuffixChecks9P5
import KiwiLean.S0047.Finite26SuffixChecks9P6
import KiwiLean.S0047.Finite26SuffixChecks9P7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid9 : tab9.toList.all good = true := by
  have h : tab9.toList = ((tab9.toList.drop 0).take 8) ++ ((tab9.toList.drop 8).take 8) ++ ((tab9.toList.drop 16).take 8) ++ ((tab9.toList.drop 24).take 8) ++ ((tab9.toList.drop 32).take 8) ++ ((tab9.toList.drop 40).take 8) ++ ((tab9.toList.drop 48).take 8) ++ ((tab9.toList.drop 56).take 8) ++ ((tab9.toList.drop 64).take 8) ++ ((tab9.toList.drop 72).take 8) ++ ((tab9.toList.drop 80).take 8) ++ ((tab9.toList.drop 88).take 8) ++ ((tab9.toList.drop 96).take 8) ++ ((tab9.toList.drop 104).take 8) ++ ((tab9.toList.drop 112).take 8) ++ ((tab9.toList.drop 120).take 8) ++ ((tab9.toList.drop 128).take 8) ++ ((tab9.toList.drop 136).take 8) ++ ((tab9.toList.drop 144).take 8) ++ ((tab9.toList.drop 152).take 8) ++ ((tab9.toList.drop 160).take 8) ++ ((tab9.toList.drop 168).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_9_0,cert_9_1,cert_9_2,cert_9_3,cert_9_4,cert_9_5,cert_9_6,cert_9_7,cert_9_8,cert_9_9,cert_9_10,cert_9_11,cert_9_12,cert_9_13,cert_9_14,cert_9_15,cert_9_16,cert_9_17,cert_9_18,cert_9_19,cert_9_20,cert_9_21,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
