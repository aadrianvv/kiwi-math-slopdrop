import KiwiLean.S0047.Finite26SuffixChecks10P0
import KiwiLean.S0047.Finite26SuffixChecks10P1
import KiwiLean.S0047.Finite26SuffixChecks10P2
import KiwiLean.S0047.Finite26SuffixChecks10P3
import KiwiLean.S0047.Finite26SuffixChecks10P4
import KiwiLean.S0047.Finite26SuffixChecks10P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid10 : tab10.toList.all good = true := by
  have h : tab10.toList = ((tab10.toList.drop 0).take 8) ++ ((tab10.toList.drop 8).take 8) ++ ((tab10.toList.drop 16).take 8) ++ ((tab10.toList.drop 24).take 8) ++ ((tab10.toList.drop 32).take 8) ++ ((tab10.toList.drop 40).take 8) ++ ((tab10.toList.drop 48).take 8) ++ ((tab10.toList.drop 56).take 8) ++ ((tab10.toList.drop 64).take 8) ++ ((tab10.toList.drop 72).take 8) ++ ((tab10.toList.drop 80).take 8) ++ ((tab10.toList.drop 88).take 8) ++ ((tab10.toList.drop 96).take 8) ++ ((tab10.toList.drop 104).take 8) ++ ((tab10.toList.drop 112).take 8) ++ ((tab10.toList.drop 120).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_10_0,cert_10_1,cert_10_2,cert_10_3,cert_10_4,cert_10_5,cert_10_6,cert_10_7,cert_10_8,cert_10_9,cert_10_10,cert_10_11,cert_10_12,cert_10_13,cert_10_14,cert_10_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
