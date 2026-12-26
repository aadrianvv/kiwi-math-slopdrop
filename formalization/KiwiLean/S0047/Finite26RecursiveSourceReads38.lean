import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows57 : List (List ℕ) := [[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,2,1,1,1,1]]
private theorem pa_57_0 : NativeSuffix.sourceFor eval [5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_57_1 : NativeSuffix.sourceFor eval [5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_57_2 : NativeSuffix.sourceFor eval [5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_57_3 : NativeSuffix.sourceFor eval [5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_57_4 : NativeSuffix.sourceFor eval [5,3,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_57_5 : NativeSuffix.sourceFor eval [5,3,2,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_57_6 : NativeSuffix.sourceFor eval [5,3,2,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
theorem pcheck57 : prows57.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows57,List.all_cons,List.all_nil,pa_57_0,pa_57_1,pa_57_2,pa_57_3,pa_57_4,pa_57_5,pa_57_6,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
