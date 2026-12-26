import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows48 : List (List ℕ) := [[4,4,4,3,2,2,2,2,2,1],[4,4,4,3,3,1,1,1,1,1,1,1,1],[4,4,4,3,3,2,1,1,1,1,1,1],[4,4,4,3,3,2,2,1,1,1,1],[4,4,4,3,3,2,2,2,1,1],[4,4,4,3,3,2,2,2,2],[4,4,4,3,3,3,1,1,1,1,1],[4,4,4,3,3,3,2,1,1,1],[4,4,4,3,3,3,2,2,1],[4,4,4,3,3,3,3,1,1],[4,4,4,3,3,3,3,2],[4,4,4,4,1,1,1,1,1,1,1,1,1,1],[4,4,4,4,2,1,1,1,1,1,1,1,1],[4,4,4,4,2,2,1,1,1,1,1,1],[4,4,4,4,2,2,2,1,1,1,1],[4,4,4,4,2,2,2,2,1,1]]
private theorem pa_48_0 : NativeSuffix.sourceFor eval [4,4,4,3,2,2,2,2,2,1] = true := by decide +kernel
private theorem pa_48_1 : NativeSuffix.sourceFor eval [4,4,4,3,3,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_48_2 : NativeSuffix.sourceFor eval [4,4,4,3,3,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_48_3 : NativeSuffix.sourceFor eval [4,4,4,3,3,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_48_4 : NativeSuffix.sourceFor eval [4,4,4,3,3,2,2,2,1,1] = true := by decide +kernel
private theorem pa_48_5 : NativeSuffix.sourceFor eval [4,4,4,3,3,2,2,2,2] = true := by decide +kernel
private theorem pa_48_6 : NativeSuffix.sourceFor eval [4,4,4,3,3,3,1,1,1,1,1] = true := by decide +kernel
private theorem pa_48_7 : NativeSuffix.sourceFor eval [4,4,4,3,3,3,2,1,1,1] = true := by decide +kernel
private theorem pa_48_8 : NativeSuffix.sourceFor eval [4,4,4,3,3,3,2,2,1] = true := by decide +kernel
private theorem pa_48_9 : NativeSuffix.sourceFor eval [4,4,4,3,3,3,3,1,1] = true := by decide +kernel
private theorem pa_48_10 : NativeSuffix.sourceFor eval [4,4,4,3,3,3,3,2] = true := by decide +kernel
private theorem pa_48_11 : NativeSuffix.sourceFor eval [4,4,4,4,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_48_12 : NativeSuffix.sourceFor eval [4,4,4,4,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_48_13 : NativeSuffix.sourceFor eval [4,4,4,4,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_48_14 : NativeSuffix.sourceFor eval [4,4,4,4,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_48_15 : NativeSuffix.sourceFor eval [4,4,4,4,2,2,2,2,1,1] = true := by decide +kernel
theorem pcheck48 : prows48.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows48,List.all_cons,List.all_nil,pa_48_0,pa_48_1,pa_48_2,pa_48_3,pa_48_4,pa_48_5,pa_48_6,pa_48_7,pa_48_8,pa_48_9,pa_48_10,pa_48_11,pa_48_12,pa_48_13,pa_48_14,pa_48_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
