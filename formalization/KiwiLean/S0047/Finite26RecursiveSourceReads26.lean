import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows41 : List (List ℕ) := [[4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,2,1,1,1,1],[4,3,3,2,2,2,2,2,2,2,1,1],[4,3,3,2,2,2,2,2,2,2,2],[4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,2,1,1,1,1,1],[4,3,3,3,2,2,2,2,2,1,1,1]]
private theorem pa_41_0 : NativeSuffix.sourceFor eval [4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_1 : NativeSuffix.sourceFor eval [4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_2 : NativeSuffix.sourceFor eval [4,3,3,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_3 : NativeSuffix.sourceFor eval [4,3,3,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_4 : NativeSuffix.sourceFor eval [4,3,3,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_41_5 : NativeSuffix.sourceFor eval [4,3,3,2,2,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_41_6 : NativeSuffix.sourceFor eval [4,3,3,2,2,2,2,2,2,2,2] = true := by decide +kernel
private theorem pa_41_7 : NativeSuffix.sourceFor eval [4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_8 : NativeSuffix.sourceFor eval [4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_9 : NativeSuffix.sourceFor eval [4,3,3,3,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_10 : NativeSuffix.sourceFor eval [4,3,3,3,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_11 : NativeSuffix.sourceFor eval [4,3,3,3,2,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_41_12 : NativeSuffix.sourceFor eval [4,3,3,3,2,2,2,2,2,1,1,1] = true := by decide +kernel
theorem pcheck41 : prows41.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows41,List.all_cons,List.all_nil,pa_41_0,pa_41_1,pa_41_2,pa_41_3,pa_41_4,pa_41_5,pa_41_6,pa_41_7,pa_41_8,pa_41_9,pa_41_10,pa_41_11,pa_41_12,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
