import KiwiLean.S0047.Finite26SuffixChecks4P0
import KiwiLean.S0047.Finite26SuffixChecks4P1
import KiwiLean.S0047.Finite26SuffixChecks4P2
import KiwiLean.S0047.Finite26SuffixChecks4P3
import KiwiLean.S0047.Finite26SuffixChecks4P4
import KiwiLean.S0047.Finite26SuffixChecks4P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid4 : tab4.toList.all good = true := by
  have h : tab4.toList = ((tab4.toList.drop 0).take 8) ++ ((tab4.toList.drop 8).take 8) ++ ((tab4.toList.drop 16).take 8) ++ ((tab4.toList.drop 24).take 8) ++ ((tab4.toList.drop 32).take 8) ++ ((tab4.toList.drop 40).take 8) ++ ((tab4.toList.drop 48).take 8) ++ ((tab4.toList.drop 56).take 8) ++ ((tab4.toList.drop 64).take 8) ++ ((tab4.toList.drop 72).take 8) ++ ((tab4.toList.drop 80).take 8) ++ ((tab4.toList.drop 88).take 8) ++ ((tab4.toList.drop 96).take 8) ++ ((tab4.toList.drop 104).take 8) ++ ((tab4.toList.drop 112).take 8) ++ ((tab4.toList.drop 120).take 8) ++ ((tab4.toList.drop 128).take 8) ++ ((tab4.toList.drop 136).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_4_0,cert_4_1,cert_4_2,cert_4_3,cert_4_4,cert_4_5,cert_4_6,cert_4_7,cert_4_8,cert_4_9,cert_4_10,cert_4_11,cert_4_12,cert_4_13,cert_4_14,cert_4_15,cert_4_16,cert_4_17,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
