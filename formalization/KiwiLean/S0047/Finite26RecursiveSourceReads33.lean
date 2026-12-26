import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows49 : List (List ℕ) := [[4,4,4,4,2,2,2,2,2],[4,4,4,4,3,1,1,1,1,1,1,1],[4,4,4,4,3,2,1,1,1,1,1],[4,4,4,4,3,2,2,1,1,1],[4,4,4,4,3,2,2,2,1],[4,4,4,4,3,3,1,1,1,1],[4,4,4,4,3,3,2,1,1],[4,4,4,4,3,3,2,2],[4,4,4,4,3,3,3,1],[4,4,4,4,4,1,1,1,1,1,1],[4,4,4,4,4,2,1,1,1,1],[4,4,4,4,4,2,2,1,1],[4,4,4,4,4,2,2,2],[4,4,4,4,4,3,1,1,1],[4,4,4,4,4,3,2,1],[4,4,4,4,4,3,3]]
private theorem pa_49_0 : NativeSuffix.sourceFor eval [4,4,4,4,2,2,2,2,2] = true := by decide +kernel
private theorem pa_49_1 : NativeSuffix.sourceFor eval [4,4,4,4,3,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_49_2 : NativeSuffix.sourceFor eval [4,4,4,4,3,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_49_3 : NativeSuffix.sourceFor eval [4,4,4,4,3,2,2,1,1,1] = true := by decide +kernel
private theorem pa_49_4 : NativeSuffix.sourceFor eval [4,4,4,4,3,2,2,2,1] = true := by decide +kernel
private theorem pa_49_5 : NativeSuffix.sourceFor eval [4,4,4,4,3,3,1,1,1,1] = true := by decide +kernel
private theorem pa_49_6 : NativeSuffix.sourceFor eval [4,4,4,4,3,3,2,1,1] = true := by decide +kernel
private theorem pa_49_7 : NativeSuffix.sourceFor eval [4,4,4,4,3,3,2,2] = true := by decide +kernel
private theorem pa_49_8 : NativeSuffix.sourceFor eval [4,4,4,4,3,3,3,1] = true := by decide +kernel
private theorem pa_49_9 : NativeSuffix.sourceFor eval [4,4,4,4,4,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_49_10 : NativeSuffix.sourceFor eval [4,4,4,4,4,2,1,1,1,1] = true := by decide +kernel
private theorem pa_49_11 : NativeSuffix.sourceFor eval [4,4,4,4,4,2,2,1,1] = true := by decide +kernel
private theorem pa_49_12 : NativeSuffix.sourceFor eval [4,4,4,4,4,2,2,2] = true := by decide +kernel
private theorem pa_49_13 : NativeSuffix.sourceFor eval [4,4,4,4,4,3,1,1,1] = true := by decide +kernel
private theorem pa_49_14 : NativeSuffix.sourceFor eval [4,4,4,4,4,3,2,1] = true := by decide +kernel
private theorem pa_49_15 : NativeSuffix.sourceFor eval [4,4,4,4,4,3,3] = true := by decide +kernel
theorem pcheck49 : prows49.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows49,List.all_cons,List.all_nil,pa_49_0,pa_49_1,pa_49_2,pa_49_3,pa_49_4,pa_49_5,pa_49_6,pa_49_7,pa_49_8,pa_49_9,pa_49_10,pa_49_11,pa_49_12,pa_49_13,pa_49_14,pa_49_15,Bool.and_true]

def prows50 : List (List ℕ) := [[4,4,4,4,4,4,1,1],[4,4,4,4,4,4,2]]
theorem pcheck50 : prows50.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows51 : List (List ℕ) := [[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck51 : prows51.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows52 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck52 : prows52.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
