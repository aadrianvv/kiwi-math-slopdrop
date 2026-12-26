import KiwiLean.S0047.Finite26RecursiveSourceChecks6P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks6P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks6P2

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val6 : tab6.toList.all good = true := by
  have h : tab6.toList = ((tab6.toList.drop 0).take 3) ++ ((tab6.toList.drop 3).take 3) ++ ((tab6.toList.drop 6).take 3) ++ ((tab6.toList.drop 9).take 3) ++ ((tab6.toList.drop 12).take 3) ++ ((tab6.toList.drop 15).take 3) ++ ((tab6.toList.drop 18).take 3) ++ ((tab6.toList.drop 21).take 1) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_6_0,cert_6_1,cert_6_2,cert_6_3,cert_6_4,cert_6_5,cert_6_6,cert_6_7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
