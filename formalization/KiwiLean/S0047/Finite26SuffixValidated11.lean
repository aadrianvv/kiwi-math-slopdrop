import KiwiLean.S0047.Finite26SuffixChecks11P0
import KiwiLean.S0047.Finite26SuffixChecks11P1
import KiwiLean.S0047.Finite26SuffixChecks11P2
import KiwiLean.S0047.Finite26SuffixChecks11P3
import KiwiLean.S0047.Finite26SuffixChecks11P4
import KiwiLean.S0047.Finite26SuffixChecks11P5
import KiwiLean.S0047.Finite26SuffixChecks11P6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid11 : tab11.toList.all good = true := by
  have h : tab11.toList = ((tab11.toList.drop 0).take 8) ++ ((tab11.toList.drop 8).take 8) ++ ((tab11.toList.drop 16).take 8) ++ ((tab11.toList.drop 24).take 8) ++ ((tab11.toList.drop 32).take 8) ++ ((tab11.toList.drop 40).take 8) ++ ((tab11.toList.drop 48).take 8) ++ ((tab11.toList.drop 56).take 8) ++ ((tab11.toList.drop 64).take 8) ++ ((tab11.toList.drop 72).take 8) ++ ((tab11.toList.drop 80).take 8) ++ ((tab11.toList.drop 88).take 8) ++ ((tab11.toList.drop 96).take 8) ++ ((tab11.toList.drop 104).take 8) ++ ((tab11.toList.drop 112).take 8) ++ ((tab11.toList.drop 120).take 8) ++ ((tab11.toList.drop 128).take 8) ++ ((tab11.toList.drop 136).take 8) ++ ((tab11.toList.drop 144).take 8) ++ ((tab11.toList.drop 152).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_11_0,cert_11_1,cert_11_2,cert_11_3,cert_11_4,cert_11_5,cert_11_6,cert_11_7,cert_11_8,cert_11_9,cert_11_10,cert_11_11,cert_11_12,cert_11_13,cert_11_14,cert_11_15,cert_11_16,cert_11_17,cert_11_18,cert_11_19,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
