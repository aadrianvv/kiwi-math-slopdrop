import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows60 : List (List ℕ) := [[5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,2,1,1,1,1,1],[5,4,2,2,2,2,2,2,2,1,1,1],[5,4,2,2,2,2,2,2,2,2,1],[5,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,2,1,1,1,1,1,1],[5,4,3,2,2,2,2,2,1,1,1,1],[5,4,3,2,2,2,2,2,2,1,1],[5,4,3,2,2,2,2,2,2,2]]
private theorem pa_60_0 : NativeSuffix.sourceFor eval [5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_1 : NativeSuffix.sourceFor eval [5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_2 : NativeSuffix.sourceFor eval [5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_3 : NativeSuffix.sourceFor eval [5,4,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_4 : NativeSuffix.sourceFor eval [5,4,2,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_5 : NativeSuffix.sourceFor eval [5,4,2,2,2,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_6 : NativeSuffix.sourceFor eval [5,4,2,2,2,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_60_7 : NativeSuffix.sourceFor eval [5,4,2,2,2,2,2,2,2,2,1] = true := by decide +kernel
private theorem pa_60_8 : NativeSuffix.sourceFor eval [5,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_9 : NativeSuffix.sourceFor eval [5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_10 : NativeSuffix.sourceFor eval [5,4,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_11 : NativeSuffix.sourceFor eval [5,4,3,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_12 : NativeSuffix.sourceFor eval [5,4,3,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_60_13 : NativeSuffix.sourceFor eval [5,4,3,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_60_14 : NativeSuffix.sourceFor eval [5,4,3,2,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_60_15 : NativeSuffix.sourceFor eval [5,4,3,2,2,2,2,2,2,2] = true := by decide +kernel
theorem pcheck60 : prows60.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows60,List.all_cons,List.all_nil,pa_60_0,pa_60_1,pa_60_2,pa_60_3,pa_60_4,pa_60_5,pa_60_6,pa_60_7,pa_60_8,pa_60_9,pa_60_10,pa_60_11,pa_60_12,pa_60_13,pa_60_14,pa_60_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
