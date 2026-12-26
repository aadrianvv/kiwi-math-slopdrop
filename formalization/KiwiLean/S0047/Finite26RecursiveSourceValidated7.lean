import KiwiLean.S0047.Finite26RecursiveSourceChecks7P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks7P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks7P2

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val7 : tab7.toList.all good = true := by
  have h : tab7.toList = ((tab7.toList.drop 0).take 3) ++ ((tab7.toList.drop 3).take 3) ++ ((tab7.toList.drop 6).take 3) ++ ((tab7.toList.drop 9).take 3) ++ ((tab7.toList.drop 12).take 3) ++ ((tab7.toList.drop 15).take 3) ++ ((tab7.toList.drop 18).take 2) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_7_0,cert_7_1,cert_7_2,cert_7_3,cert_7_4,cert_7_5,cert_7_6,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
