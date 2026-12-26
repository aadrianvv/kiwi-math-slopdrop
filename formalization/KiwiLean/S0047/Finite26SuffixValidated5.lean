import KiwiLean.S0047.Finite26SuffixChecks5P0
import KiwiLean.S0047.Finite26SuffixChecks5P1
import KiwiLean.S0047.Finite26SuffixChecks5P2
import KiwiLean.S0047.Finite26SuffixChecks5P3
import KiwiLean.S0047.Finite26SuffixChecks5P4
import KiwiLean.S0047.Finite26SuffixChecks5P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid5 : tab5.toList.all good = true := by
  have h : tab5.toList = ((tab5.toList.drop 0).take 8) ++ ((tab5.toList.drop 8).take 8) ++ ((tab5.toList.drop 16).take 8) ++ ((tab5.toList.drop 24).take 8) ++ ((tab5.toList.drop 32).take 8) ++ ((tab5.toList.drop 40).take 8) ++ ((tab5.toList.drop 48).take 8) ++ ((tab5.toList.drop 56).take 8) ++ ((tab5.toList.drop 64).take 8) ++ ((tab5.toList.drop 72).take 8) ++ ((tab5.toList.drop 80).take 8) ++ ((tab5.toList.drop 88).take 8) ++ ((tab5.toList.drop 96).take 8) ++ ((tab5.toList.drop 104).take 8) ++ ((tab5.toList.drop 112).take 8) ++ ((tab5.toList.drop 120).take 8) ++ ((tab5.toList.drop 128).take 8) ++ ((tab5.toList.drop 136).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_5_0,cert_5_1,cert_5_2,cert_5_3,cert_5_4,cert_5_5,cert_5_6,cert_5_7,cert_5_8,cert_5_9,cert_5_10,cert_5_11,cert_5_12,cert_5_13,cert_5_14,cert_5_15,cert_5_16,cert_5_17,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
