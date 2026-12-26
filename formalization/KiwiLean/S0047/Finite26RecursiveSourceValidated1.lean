import KiwiLean.S0047.Finite26RecursiveSourceChecks1P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks1P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks1P2

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val1 : tab1.toList.all good = true := by
  have h : tab1.toList = ((tab1.toList.drop 0).take 3) ++ ((tab1.toList.drop 3).take 3) ++ ((tab1.toList.drop 6).take 3) ++ ((tab1.toList.drop 9).take 3) ++ ((tab1.toList.drop 12).take 3) ++ ((tab1.toList.drop 15).take 3) ++ ((tab1.toList.drop 18).take 1) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_1_0,cert_1_1,cert_1_2,cert_1_3,cert_1_4,cert_1_5,cert_1_6,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
