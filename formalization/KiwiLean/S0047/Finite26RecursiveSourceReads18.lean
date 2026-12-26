import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows29 : List (List ℕ) := [[3,3,3,3,2,2,2,2,2,2,1,1],[3,3,3,3,2,2,2,2,2,2,2],[3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,2,1,1,1,1,1,1,1],[3,3,3,3,3,2,2,2,1,1,1,1,1],[3,3,3,3,3,2,2,2,2,1,1,1],[3,3,3,3,3,2,2,2,2,2,1],[3,3,3,3,3,3,1,1,1,1,1,1,1,1],[3,3,3,3,3,3,2,1,1,1,1,1,1]]
private theorem pa_29_0 : NativeSuffix.sourceFor eval [3,3,3,3,2,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_29_1 : NativeSuffix.sourceFor eval [3,3,3,3,2,2,2,2,2,2,2] = true := by decide +kernel
private theorem pa_29_2 : NativeSuffix.sourceFor eval [3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_29_3 : NativeSuffix.sourceFor eval [3,3,3,3,3,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_29_4 : NativeSuffix.sourceFor eval [3,3,3,3,3,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_29_5 : NativeSuffix.sourceFor eval [3,3,3,3,3,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_29_6 : NativeSuffix.sourceFor eval [3,3,3,3,3,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_29_7 : NativeSuffix.sourceFor eval [3,3,3,3,3,2,2,2,2,2,1] = true := by decide +kernel
private theorem pa_29_8 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_29_9 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,2,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck29 : prows29.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows29,List.all_cons,List.all_nil,pa_29_0,pa_29_1,pa_29_2,pa_29_3,pa_29_4,pa_29_5,pa_29_6,pa_29_7,pa_29_8,pa_29_9,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
