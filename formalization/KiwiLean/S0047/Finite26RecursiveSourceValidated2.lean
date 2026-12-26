import KiwiLean.S0047.Finite26RecursiveSourceChecks2P0
import KiwiLean.S0047.Finite26RecursiveSourceChecks2P1
import KiwiLean.S0047.Finite26RecursiveSourceChecks2P2
import KiwiLean.S0047.Finite26RecursiveSourceChecks2P3

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem val2 : tab2.toList.all good = true := by
  have h : tab2.toList = ((tab2.toList.drop 0).take 3) ++ ((tab2.toList.drop 3).take 3) ++ ((tab2.toList.drop 6).take 3) ++ ((tab2.toList.drop 9).take 3) ++ ((tab2.toList.drop 12).take 3) ++ ((tab2.toList.drop 15).take 3) ++ ((tab2.toList.drop 18).take 3) ++ ((tab2.toList.drop 21).take 3) ++ ((tab2.toList.drop 24).take 3) ++ ((tab2.toList.drop 27).take 2) := by decide +kernel
  rw [h]
  simp only [List.all_append,cert_2_0,cert_2_1,cert_2_2,cert_2_3,cert_2_4,cert_2_5,cert_2_6,cert_2_7,cert_2_8,cert_2_9,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
