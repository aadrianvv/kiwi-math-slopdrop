import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows42 : List (List ℕ) := [[4,3,3,3,2,2,2,2,2,2,1],[4,3,3,3,3,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,2,1,1,1,1,1,1],[4,3,3,3,3,2,2,2,1,1,1,1],[4,3,3,3,3,2,2,2,2,1,1],[4,3,3,3,3,2,2,2,2,2],[4,3,3,3,3,3,1,1,1,1,1,1,1],[4,3,3,3,3,3,2,1,1,1,1,1],[4,3,3,3,3,3,2,2,1,1,1],[4,3,3,3,3,3,2,2,2,1],[4,3,3,3,3,3,3,1,1,1,1],[4,3,3,3,3,3,3,2,1,1],[4,3,3,3,3,3,3,2,2],[4,3,3,3,3,3,3,3,1]]
private theorem pa_42_0 : NativeSuffix.sourceFor eval [4,3,3,3,2,2,2,2,2,2,1] = true := by decide +kernel
private theorem pa_42_1 : NativeSuffix.sourceFor eval [4,3,3,3,3,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_42_2 : NativeSuffix.sourceFor eval [4,3,3,3,3,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_42_3 : NativeSuffix.sourceFor eval [4,3,3,3,3,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_42_4 : NativeSuffix.sourceFor eval [4,3,3,3,3,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_42_5 : NativeSuffix.sourceFor eval [4,3,3,3,3,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_42_6 : NativeSuffix.sourceFor eval [4,3,3,3,3,2,2,2,2,2] = true := by decide +kernel
private theorem pa_42_7 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_42_8 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_42_9 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,2,2,1,1,1] = true := by decide +kernel
private theorem pa_42_10 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,2,2,2,1] = true := by decide +kernel
private theorem pa_42_11 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,3,1,1,1,1] = true := by decide +kernel
private theorem pa_42_12 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,3,2,1,1] = true := by decide +kernel
private theorem pa_42_13 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,3,2,2] = true := by decide +kernel
private theorem pa_42_14 : NativeSuffix.sourceFor eval [4,3,3,3,3,3,3,3,1] = true := by decide +kernel
theorem pcheck42 : prows42.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows42,List.all_cons,List.all_nil,pa_42_0,pa_42_1,pa_42_2,pa_42_3,pa_42_4,pa_42_5,pa_42_6,pa_42_7,pa_42_8,pa_42_9,pa_42_10,pa_42_11,pa_42_12,pa_42_13,pa_42_14,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
