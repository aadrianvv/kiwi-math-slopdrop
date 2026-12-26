import KiwiLean.S0047.Finite26SuffixChecks14P0
import KiwiLean.S0047.Finite26SuffixChecks14P1
import KiwiLean.S0047.Finite26SuffixChecks14P2
import KiwiLean.S0047.Finite26SuffixChecks14P3
import KiwiLean.S0047.Finite26SuffixChecks14P4
import KiwiLean.S0047.Finite26SuffixChecks14P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid14 : tab14.toList.all good = true := by
  have h : tab14.toList = ((tab14.toList.drop 0).take 8) ++ ((tab14.toList.drop 8).take 8) ++ ((tab14.toList.drop 16).take 8) ++ ((tab14.toList.drop 24).take 8) ++ ((tab14.toList.drop 32).take 8) ++ ((tab14.toList.drop 40).take 8) ++ ((tab14.toList.drop 48).take 8) ++ ((tab14.toList.drop 56).take 8) ++ ((tab14.toList.drop 64).take 8) ++ ((tab14.toList.drop 72).take 8) ++ ((tab14.toList.drop 80).take 8) ++ ((tab14.toList.drop 88).take 8) ++ ((tab14.toList.drop 96).take 8) ++ ((tab14.toList.drop 104).take 8) ++ ((tab14.toList.drop 112).take 8) ++ ((tab14.toList.drop 120).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_14_0,cert_14_1,cert_14_2,cert_14_3,cert_14_4,cert_14_5,cert_14_6,cert_14_7,cert_14_8,cert_14_9,cert_14_10,cert_14_11,cert_14_12,cert_14_13,cert_14_14,cert_14_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
