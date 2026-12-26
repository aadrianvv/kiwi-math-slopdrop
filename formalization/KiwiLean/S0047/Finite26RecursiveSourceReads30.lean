import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows46 : List (List ℕ) := [[4,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,2,1,1,1,1,1,1],[4,4,3,3,2,2,2,2,1,1,1,1],[4,4,3,3,2,2,2,2,2,1,1],[4,4,3,3,2,2,2,2,2,2],[4,4,3,3,3,1,1,1,1,1,1,1,1,1],[4,4,3,3,3,2,1,1,1,1,1,1,1],[4,4,3,3,3,2,2,1,1,1,1,1],[4,4,3,3,3,2,2,2,1,1,1],[4,4,3,3,3,2,2,2,2,1],[4,4,3,3,3,3,1,1,1,1,1,1],[4,4,3,3,3,3,2,1,1,1,1],[4,4,3,3,3,3,2,2,1,1],[4,4,3,3,3,3,2,2,2]]
private theorem pa_46_0 : NativeSuffix.sourceFor eval [4,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_1 : NativeSuffix.sourceFor eval [4,4,3,3,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_2 : NativeSuffix.sourceFor eval [4,4,3,3,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_3 : NativeSuffix.sourceFor eval [4,4,3,3,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_4 : NativeSuffix.sourceFor eval [4,4,3,3,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_46_5 : NativeSuffix.sourceFor eval [4,4,3,3,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_46_6 : NativeSuffix.sourceFor eval [4,4,3,3,2,2,2,2,2,2] = true := by decide +kernel
private theorem pa_46_7 : NativeSuffix.sourceFor eval [4,4,3,3,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_8 : NativeSuffix.sourceFor eval [4,4,3,3,3,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_9 : NativeSuffix.sourceFor eval [4,4,3,3,3,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_10 : NativeSuffix.sourceFor eval [4,4,3,3,3,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_46_11 : NativeSuffix.sourceFor eval [4,4,3,3,3,2,2,2,2,1] = true := by decide +kernel
private theorem pa_46_12 : NativeSuffix.sourceFor eval [4,4,3,3,3,3,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_46_13 : NativeSuffix.sourceFor eval [4,4,3,3,3,3,2,1,1,1,1] = true := by decide +kernel
private theorem pa_46_14 : NativeSuffix.sourceFor eval [4,4,3,3,3,3,2,2,1,1] = true := by decide +kernel
private theorem pa_46_15 : NativeSuffix.sourceFor eval [4,4,3,3,3,3,2,2,2] = true := by decide +kernel
theorem pcheck46 : prows46.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows46,List.all_cons,List.all_nil,pa_46_0,pa_46_1,pa_46_2,pa_46_3,pa_46_4,pa_46_5,pa_46_6,pa_46_7,pa_46_8,pa_46_9,pa_46_10,pa_46_11,pa_46_12,pa_46_13,pa_46_14,pa_46_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
