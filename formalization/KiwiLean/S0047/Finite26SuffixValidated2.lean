import KiwiLean.S0047.Finite26SuffixChecks2P0
import KiwiLean.S0047.Finite26SuffixChecks2P1
import KiwiLean.S0047.Finite26SuffixChecks2P2
import KiwiLean.S0047.Finite26SuffixChecks2P3
import KiwiLean.S0047.Finite26SuffixChecks2P4
import KiwiLean.S0047.Finite26SuffixChecks2P5
import KiwiLean.S0047.Finite26SuffixChecks2P6
import KiwiLean.S0047.Finite26SuffixChecks2P7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid2 : tab2.toList.all good = true := by
  have h : tab2.toList = ((tab2.toList.drop 0).take 8) ++ ((tab2.toList.drop 8).take 8) ++ ((tab2.toList.drop 16).take 8) ++ ((tab2.toList.drop 24).take 8) ++ ((tab2.toList.drop 32).take 8) ++ ((tab2.toList.drop 40).take 8) ++ ((tab2.toList.drop 48).take 8) ++ ((tab2.toList.drop 56).take 8) ++ ((tab2.toList.drop 64).take 8) ++ ((tab2.toList.drop 72).take 8) ++ ((tab2.toList.drop 80).take 8) ++ ((tab2.toList.drop 88).take 8) ++ ((tab2.toList.drop 96).take 8) ++ ((tab2.toList.drop 104).take 8) ++ ((tab2.toList.drop 112).take 8) ++ ((tab2.toList.drop 120).take 8) ++ ((tab2.toList.drop 128).take 8) ++ ((tab2.toList.drop 136).take 8) ++ ((tab2.toList.drop 144).take 8) ++ ((tab2.toList.drop 152).take 8) ++ ((tab2.toList.drop 160).take 8) ++ ((tab2.toList.drop 168).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_2_0,cert_2_1,cert_2_2,cert_2_3,cert_2_4,cert_2_5,cert_2_6,cert_2_7,cert_2_8,cert_2_9,cert_2_10,cert_2_11,cert_2_12,cert_2_13,cert_2_14,cert_2_15,cert_2_16,cert_2_17,cert_2_18,cert_2_19,cert_2_20,cert_2_21,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
