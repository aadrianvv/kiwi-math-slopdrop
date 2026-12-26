import KiwiLean.S0047.Finite26RecursiveSourceChecks4P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks4P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks4P2

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val4 : tab4.toList.all good = true := by
  have h : tab4.toList = ((tab4.toList.drop 0).take 3) ++ ((tab4.toList.drop 3).take 3) ++ ((tab4.toList.drop 6).take 3) ++ ((tab4.toList.drop 9).take 3) ++ ((tab4.toList.drop 12).take 3) ++ ((tab4.toList.drop 15).take 3) ++ ((tab4.toList.drop 18).take 3) ++ ((tab4.toList.drop 21).take 3) ++ ((tab4.toList.drop 24).take 3) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_4_0,cert_4_1,cert_4_2,cert_4_3,cert_4_4,cert_4_5,cert_4_6,cert_4_7,cert_4_8,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
