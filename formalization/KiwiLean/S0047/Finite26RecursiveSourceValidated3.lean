import KiwiLean.S0047.Finite26RecursiveSourceChecks3P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks3P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks3P2

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val3 : tab3.toList.all good = true := by
  have h : tab3.toList = ((tab3.toList.drop 0).take 3) ++ ((tab3.toList.drop 3).take 3) ++ ((tab3.toList.drop 6).take 3) ++ ((tab3.toList.drop 9).take 3) ++ ((tab3.toList.drop 12).take 3) ++ ((tab3.toList.drop 15).take 3) ++ ((tab3.toList.drop 18).take 3) ++ ((tab3.toList.drop 21).take 1) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_3_0,cert_3_1,cert_3_2,cert_3_3,cert_3_4,cert_3_5,cert_3_6,cert_3_7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
