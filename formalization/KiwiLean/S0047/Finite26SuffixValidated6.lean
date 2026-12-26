import KiwiLean.S0047.Finite26SuffixChecks6P0
import KiwiLean.S0047.Finite26SuffixChecks6P1
import KiwiLean.S0047.Finite26SuffixChecks6P2
import KiwiLean.S0047.Finite26SuffixChecks6P3
import KiwiLean.S0047.Finite26SuffixChecks6P4
import KiwiLean.S0047.Finite26SuffixChecks6P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid6 : tab6.toList.all good = true := by
  have h : tab6.toList = ((tab6.toList.drop 0).take 8) ++ ((tab6.toList.drop 8).take 8) ++ ((tab6.toList.drop 16).take 8) ++ ((tab6.toList.drop 24).take 8) ++ ((tab6.toList.drop 32).take 8) ++ ((tab6.toList.drop 40).take 8) ++ ((tab6.toList.drop 48).take 8) ++ ((tab6.toList.drop 56).take 8) ++ ((tab6.toList.drop 64).take 8) ++ ((tab6.toList.drop 72).take 8) ++ ((tab6.toList.drop 80).take 8) ++ ((tab6.toList.drop 88).take 8) ++ ((tab6.toList.drop 96).take 8) ++ ((tab6.toList.drop 104).take 8) ++ ((tab6.toList.drop 112).take 8) ++ ((tab6.toList.drop 120).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_6_0,cert_6_1,cert_6_2,cert_6_3,cert_6_4,cert_6_5,cert_6_6,cert_6_7,cert_6_8,cert_6_9,cert_6_10,cert_6_11,cert_6_12,cert_6_13,cert_6_14,cert_6_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
