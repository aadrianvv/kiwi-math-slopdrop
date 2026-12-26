import KiwiLean.S0047.Finite26SuffixChecks15P0
import KiwiLean.S0047.Finite26SuffixChecks15P1
import KiwiLean.S0047.Finite26SuffixChecks15P2
import KiwiLean.S0047.Finite26SuffixChecks15P3
import KiwiLean.S0047.Finite26SuffixChecks15P4
import KiwiLean.S0047.Finite26SuffixChecks15P5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem valid15 : tab15.toList.all good = true := by
  have h : tab15.toList = ((tab15.toList.drop 0).take 8) ++ ((tab15.toList.drop 8).take 8) ++ ((tab15.toList.drop 16).take 8) ++ ((tab15.toList.drop 24).take 8) ++ ((tab15.toList.drop 32).take 8) ++ ((tab15.toList.drop 40).take 8) ++ ((tab15.toList.drop 48).take 8) ++ ((tab15.toList.drop 56).take 8) ++ ((tab15.toList.drop 64).take 8) ++ ((tab15.toList.drop 72).take 8) ++ ((tab15.toList.drop 80).take 8) ++ ((tab15.toList.drop 88).take 8) ++ ((tab15.toList.drop 96).take 8) ++ ((tab15.toList.drop 104).take 8) ++ ((tab15.toList.drop 112).take 8) ++ ((tab15.toList.drop 120).take 8) ++ ((tab15.toList.drop 128).take 8) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_15_0,cert_15_1,cert_15_2,cert_15_3,cert_15_4,cert_15_5,cert_15_6,cert_15_7,cert_15_8,cert_15_9,cert_15_10,cert_15_11,cert_15_12,cert_15_13,cert_15_14,cert_15_15,cert_15_16,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
