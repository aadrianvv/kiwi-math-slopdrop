import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows58 : List (List ℕ) := [[5,3,2,2,2,2,2,2,2,2,1,1],[5,3,2,2,2,2,2,2,2,2,2],[5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,2,1,1,1,1,1],[5,3,3,2,2,2,2,2,2,1,1,1],[5,3,3,2,2,2,2,2,2,2,1],[5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,2,1,1,1,1,1,1],[5,3,3,3,2,2,2,2,1,1,1,1],[5,3,3,3,2,2,2,2,2,1,1]]
private theorem pa_58_0 : NativeSuffix.sourceFor eval [5,3,2,2,2,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_58_1 : NativeSuffix.sourceFor eval [5,3,2,2,2,2,2,2,2,2,2] = true := by decide +kernel
private theorem pa_58_2 : NativeSuffix.sourceFor eval [5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_3 : NativeSuffix.sourceFor eval [5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_4 : NativeSuffix.sourceFor eval [5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_5 : NativeSuffix.sourceFor eval [5,3,3,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_6 : NativeSuffix.sourceFor eval [5,3,3,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_7 : NativeSuffix.sourceFor eval [5,3,3,2,2,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_8 : NativeSuffix.sourceFor eval [5,3,3,2,2,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_58_9 : NativeSuffix.sourceFor eval [5,3,3,2,2,2,2,2,2,2,1] = true := by decide +kernel
private theorem pa_58_10 : NativeSuffix.sourceFor eval [5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_11 : NativeSuffix.sourceFor eval [5,3,3,3,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_12 : NativeSuffix.sourceFor eval [5,3,3,3,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_13 : NativeSuffix.sourceFor eval [5,3,3,3,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_58_14 : NativeSuffix.sourceFor eval [5,3,3,3,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_58_15 : NativeSuffix.sourceFor eval [5,3,3,3,2,2,2,2,2,1,1] = true := by decide +kernel
theorem pcheck58 : prows58.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows58,List.all_cons,List.all_nil,pa_58_0,pa_58_1,pa_58_2,pa_58_3,pa_58_4,pa_58_5,pa_58_6,pa_58_7,pa_58_8,pa_58_9,pa_58_10,pa_58_11,pa_58_12,pa_58_13,pa_58_14,pa_58_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
