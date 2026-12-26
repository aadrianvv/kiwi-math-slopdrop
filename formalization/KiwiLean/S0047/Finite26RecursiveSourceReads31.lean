import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows47 : List (List ℕ) := [[4,4,3,3,3,3,3,1,1,1],[4,4,3,3,3,3,3,2,1],[4,4,3,3,3,3,3,3],[4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,2,1,1,1,1,1,1],[4,4,4,2,2,2,2,2,1,1,1,1],[4,4,4,2,2,2,2,2,2,1,1],[4,4,4,2,2,2,2,2,2,2],[4,4,4,3,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,2,1,1,1,1,1,1,1],[4,4,4,3,2,2,2,1,1,1,1,1],[4,4,4,3,2,2,2,2,1,1,1]]
private theorem pa_47_0 : NativeSuffix.sourceFor eval [4,4,3,3,3,3,3,1,1,1] = true := by decide +kernel
private theorem pa_47_1 : NativeSuffix.sourceFor eval [4,4,3,3,3,3,3,2,1] = true := by decide +kernel
private theorem pa_47_2 : NativeSuffix.sourceFor eval [4,4,3,3,3,3,3,3] = true := by decide +kernel
private theorem pa_47_3 : NativeSuffix.sourceFor eval [4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_4 : NativeSuffix.sourceFor eval [4,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_5 : NativeSuffix.sourceFor eval [4,4,4,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_6 : NativeSuffix.sourceFor eval [4,4,4,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_7 : NativeSuffix.sourceFor eval [4,4,4,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_8 : NativeSuffix.sourceFor eval [4,4,4,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_47_9 : NativeSuffix.sourceFor eval [4,4,4,2,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_47_10 : NativeSuffix.sourceFor eval [4,4,4,2,2,2,2,2,2,2] = true := by decide +kernel
private theorem pa_47_11 : NativeSuffix.sourceFor eval [4,4,4,3,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_12 : NativeSuffix.sourceFor eval [4,4,4,3,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_13 : NativeSuffix.sourceFor eval [4,4,4,3,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_14 : NativeSuffix.sourceFor eval [4,4,4,3,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_47_15 : NativeSuffix.sourceFor eval [4,4,4,3,2,2,2,2,1,1,1] = true := by decide +kernel
theorem pcheck47 : prows47.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows47,List.all_cons,List.all_nil,pa_47_0,pa_47_1,pa_47_2,pa_47_3,pa_47_4,pa_47_5,pa_47_6,pa_47_7,pa_47_8,pa_47_9,pa_47_10,pa_47_11,pa_47_12,pa_47_13,pa_47_14,pa_47_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
