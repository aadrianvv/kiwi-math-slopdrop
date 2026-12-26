import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows61 : List (List ℕ) := [[5,4,3,3,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,2,1,1,1,1,1,1,1],[5,4,3,3,2,2,2,1,1,1,1,1],[5,4,3,3,2,2,2,2,1,1,1],[5,4,3,3,2,2,2,2,2,1],[5,4,3,3,3,1,1,1,1,1,1,1,1],[5,4,3,3,3,2,1,1,1,1,1,1],[5,4,3,3,3,2,2,1,1,1,1],[5,4,3,3,3,2,2,2,1,1],[5,4,3,3,3,2,2,2,2],[5,4,3,3,3,3,1,1,1,1,1],[5,4,3,3,3,3,2,1,1,1],[5,4,3,3,3,3,2,2,1],[5,4,3,3,3,3,3,1,1],[5,4,3,3,3,3,3,2]]
private theorem pa_61_0 : NativeSuffix.sourceFor eval [5,4,3,3,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_61_1 : NativeSuffix.sourceFor eval [5,4,3,3,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_61_2 : NativeSuffix.sourceFor eval [5,4,3,3,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_61_3 : NativeSuffix.sourceFor eval [5,4,3,3,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_61_4 : NativeSuffix.sourceFor eval [5,4,3,3,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_61_5 : NativeSuffix.sourceFor eval [5,4,3,3,2,2,2,2,2,1] = true := by decide +kernel
private theorem pa_61_6 : NativeSuffix.sourceFor eval [5,4,3,3,3,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_61_7 : NativeSuffix.sourceFor eval [5,4,3,3,3,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_61_8 : NativeSuffix.sourceFor eval [5,4,3,3,3,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_61_9 : NativeSuffix.sourceFor eval [5,4,3,3,3,2,2,2,1,1] = true := by decide +kernel
private theorem pa_61_10 : NativeSuffix.sourceFor eval [5,4,3,3,3,2,2,2,2] = true := by decide +kernel
private theorem pa_61_11 : NativeSuffix.sourceFor eval [5,4,3,3,3,3,1,1,1,1,1] = true := by decide +kernel
private theorem pa_61_12 : NativeSuffix.sourceFor eval [5,4,3,3,3,3,2,1,1,1] = true := by decide +kernel
private theorem pa_61_13 : NativeSuffix.sourceFor eval [5,4,3,3,3,3,2,2,1] = true := by decide +kernel
private theorem pa_61_14 : NativeSuffix.sourceFor eval [5,4,3,3,3,3,3,1,1] = true := by decide +kernel
private theorem pa_61_15 : NativeSuffix.sourceFor eval [5,4,3,3,3,3,3,2] = true := by decide +kernel
theorem pcheck61 : prows61.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows61,List.all_cons,List.all_nil,pa_61_0,pa_61_1,pa_61_2,pa_61_3,pa_61_4,pa_61_5,pa_61_6,pa_61_7,pa_61_8,pa_61_9,pa_61_10,pa_61_11,pa_61_12,pa_61_13,pa_61_14,pa_61_15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
