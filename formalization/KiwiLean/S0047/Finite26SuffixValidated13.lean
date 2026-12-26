import KiwiLean.S0047.Finite26SuffixChecks13P0
import KiwiLean.S0047.Finite26SuffixChecks13P1
import KiwiLean.S0047.Finite26SuffixChecks13P2
import KiwiLean.S0047.Finite26SuffixChecks13P3
import KiwiLean.S0047.Finite26SuffixChecks13P4
import KiwiLean.S0047.Finite26SuffixChecks13P5
import KiwiLean.S0047.Finite26SuffixChecks13P6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid13 : tab13.toList.all good = true := by
  have h : tab13.toList = ((tab13.toList.drop 0).take 8) ++ ((tab13.toList.drop 8).take 8) ++ ((tab13.toList.drop 16).take 8) ++ ((tab13.toList.drop 24).take 8) ++ ((tab13.toList.drop 32).take 8) ++ ((tab13.toList.drop 40).take 8) ++ ((tab13.toList.drop 48).take 8) ++ ((tab13.toList.drop 56).take 8) ++ ((tab13.toList.drop 64).take 8) ++ ((tab13.toList.drop 72).take 8) ++ ((tab13.toList.drop 80).take 8) ++ ((tab13.toList.drop 88).take 8) ++ ((tab13.toList.drop 96).take 8) ++ ((tab13.toList.drop 104).take 8) ++ ((tab13.toList.drop 112).take 8) ++ ((tab13.toList.drop 120).take 8) ++ ((tab13.toList.drop 128).take 8) ++ ((tab13.toList.drop 136).take 8) ++ ((tab13.toList.drop 144).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_13_0,cert_13_1,cert_13_2,cert_13_3,cert_13_4,cert_13_5,cert_13_6,cert_13_7,cert_13_8,cert_13_9,cert_13_10,cert_13_11,cert_13_12,cert_13_13,cert_13_14,cert_13_15,cert_13_16,cert_13_17,cert_13_18,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
