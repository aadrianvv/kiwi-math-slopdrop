import KiwiLean.S0047.Finite26SuffixChecks12P0
import KiwiLean.S0047.Finite26SuffixChecks12P1
import KiwiLean.S0047.Finite26SuffixChecks12P2
import KiwiLean.S0047.Finite26SuffixChecks12P3
import KiwiLean.S0047.Finite26SuffixChecks12P4
import KiwiLean.S0047.Finite26SuffixChecks12P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid12 : tab12.toList.all good = true := by
  have h : tab12.toList = ((tab12.toList.drop 0).take 8) ++ ((tab12.toList.drop 8).take 8) ++ ((tab12.toList.drop 16).take 8) ++ ((tab12.toList.drop 24).take 8) ++ ((tab12.toList.drop 32).take 8) ++ ((tab12.toList.drop 40).take 8) ++ ((tab12.toList.drop 48).take 8) ++ ((tab12.toList.drop 56).take 8) ++ ((tab12.toList.drop 64).take 8) ++ ((tab12.toList.drop 72).take 8) ++ ((tab12.toList.drop 80).take 8) ++ ((tab12.toList.drop 88).take 8) ++ ((tab12.toList.drop 96).take 8) ++ ((tab12.toList.drop 104).take 8) ++ ((tab12.toList.drop 112).take 8) ++ ((tab12.toList.drop 120).take 8) ++ ((tab12.toList.drop 128).take 8) ++ ((tab12.toList.drop 136).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_12_0,cert_12_1,cert_12_2,cert_12_3,cert_12_4,cert_12_5,cert_12_6,cert_12_7,cert_12_8,cert_12_9,cert_12_10,cert_12_11,cert_12_12,cert_12_13,cert_12_14,cert_12_15,cert_12_16,cert_12_17,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
