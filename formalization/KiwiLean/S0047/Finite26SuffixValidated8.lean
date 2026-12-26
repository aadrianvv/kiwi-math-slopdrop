import KiwiLean.S0047.Finite26SuffixChecks8P0
import KiwiLean.S0047.Finite26SuffixChecks8P1
import KiwiLean.S0047.Finite26SuffixChecks8P2
import KiwiLean.S0047.Finite26SuffixChecks8P3
import KiwiLean.S0047.Finite26SuffixChecks8P4
import KiwiLean.S0047.Finite26SuffixChecks8P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid8 : tab8.toList.all good = true := by
  have h : tab8.toList = ((tab8.toList.drop 0).take 8) ++ ((tab8.toList.drop 8).take 8) ++ ((tab8.toList.drop 16).take 8) ++ ((tab8.toList.drop 24).take 8) ++ ((tab8.toList.drop 32).take 8) ++ ((tab8.toList.drop 40).take 8) ++ ((tab8.toList.drop 48).take 8) ++ ((tab8.toList.drop 56).take 8) ++ ((tab8.toList.drop 64).take 8) ++ ((tab8.toList.drop 72).take 8) ++ ((tab8.toList.drop 80).take 8) ++ ((tab8.toList.drop 88).take 8) ++ ((tab8.toList.drop 96).take 8) ++ ((tab8.toList.drop 104).take 8) ++ ((tab8.toList.drop 112).take 8) ++ ((tab8.toList.drop 120).take 8) ++ ((tab8.toList.drop 128).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_8_0,cert_8_1,cert_8_2,cert_8_3,cert_8_4,cert_8_5,cert_8_6,cert_8_7,cert_8_8,cert_8_9,cert_8_10,cert_8_11,cert_8_12,cert_8_13,cert_8_14,cert_8_15,cert_8_16,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
