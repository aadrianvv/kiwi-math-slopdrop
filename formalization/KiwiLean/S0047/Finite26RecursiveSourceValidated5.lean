import KiwiLean.S0047.Finite26RecursiveSourceChecks5P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks5P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks5P2

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val5 : tab5.toList.all good = true := by
  have h : tab5.toList = ((tab5.toList.drop 0).take 3) ++ ((tab5.toList.drop 3).take 3) ++ ((tab5.toList.drop 6).take 3) ++ ((tab5.toList.drop 9).take 3) ++ ((tab5.toList.drop 12).take 3) ++ ((tab5.toList.drop 15).take 3) ++ ((tab5.toList.drop 18).take 3) ++ ((tab5.toList.drop 21).take 1) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_5_0,cert_5_1,cert_5_2,cert_5_3,cert_5_4,cert_5_5,cert_5_6,cert_5_7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
