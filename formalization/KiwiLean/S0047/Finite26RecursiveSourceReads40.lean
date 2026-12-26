import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows59 : List (List ℕ) := [[5,3,3,3,2,2,2,2,2,2],[5,3,3,3,3,1,1,1,1,1,1,1,1,1],[5,3,3,3,3,2,1,1,1,1,1,1,1],[5,3,3,3,3,2,2,1,1,1,1,1],[5,3,3,3,3,2,2,2,1,1,1],[5,3,3,3,3,2,2,2,2,1],[5,3,3,3,3,3,1,1,1,1,1,1],[5,3,3,3,3,3,2,1,1,1,1],[5,3,3,3,3,3,2,2,1,1],[5,3,3,3,3,3,2,2,2],[5,3,3,3,3,3,3,1,1,1],[5,3,3,3,3,3,3,2,1],[5,3,3,3,3,3,3,3],[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
private theorem pa_59_0 : NativeSuffix.sourceFor eval [5,3,3,3,2,2,2,2,2,2] = true := by decide +kernel
private theorem pa_59_1 : NativeSuffix.sourceFor eval [5,3,3,3,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_59_2 : NativeSuffix.sourceFor eval [5,3,3,3,3,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_59_3 : NativeSuffix.sourceFor eval [5,3,3,3,3,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_59_4 : NativeSuffix.sourceFor eval [5,3,3,3,3,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_59_5 : NativeSuffix.sourceFor eval [5,3,3,3,3,2,2,2,2,1] = true := by decide +kernel
private theorem pa_59_6 : NativeSuffix.sourceFor eval [5,3,3,3,3,3,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_59_7 : NativeSuffix.sourceFor eval [5,3,3,3,3,3,2,1,1,1,1] = true := by decide +kernel
private theorem pa_59_8 : NativeSuffix.sourceFor eval [5,3,3,3,3,3,2,2,1,1] = true := by decide +kernel
private theorem pa_59_9 : NativeSuffix.sourceFor eval [5,3,3,3,3,3,2,2,2] = true := by decide +kernel
private theorem pa_59_10 : NativeSuffix.sourceFor eval [5,3,3,3,3,3,3,1,1,1] = true := by decide +kernel
private theorem pa_59_11 : NativeSuffix.sourceFor eval [5,3,3,3,3,3,3,2,1] = true := by decide +kernel
private theorem pa_59_12 : NativeSuffix.sourceFor eval [5,3,3,3,3,3,3,3] = true := by decide +kernel
private theorem pa_59_13 : NativeSuffix.sourceFor eval [5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck59 : prows59.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows59,List.all_cons,List.all_nil,pa_59_0,pa_59_1,pa_59_2,pa_59_3,pa_59_4,pa_59_5,pa_59_6,pa_59_7,pa_59_8,pa_59_9,pa_59_10,pa_59_11,pa_59_12,pa_59_13,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
