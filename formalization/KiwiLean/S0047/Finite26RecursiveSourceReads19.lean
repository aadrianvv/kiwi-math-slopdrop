import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows30 : List (List ℕ) := [[3,3,3,3,3,3,2,2,1,1,1,1],[3,3,3,3,3,3,2,2,2,1,1],[3,3,3,3,3,3,2,2,2,2],[3,3,3,3,3,3,3,1,1,1,1,1],[3,3,3,3,3,3,3,2,1,1,1],[3,3,3,3,3,3,3,2,2,1],[3,3,3,3,3,3,3,3,1,1],[3,3,3,3,3,3,3,3,2],[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
private theorem pa_30_0 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_30_1 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,2,2,2,1,1] = true := by decide +kernel
private theorem pa_30_2 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,2,2,2,2] = true := by decide +kernel
private theorem pa_30_3 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,3,1,1,1,1,1] = true := by decide +kernel
private theorem pa_30_4 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,3,2,1,1,1] = true := by decide +kernel
private theorem pa_30_5 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,3,2,2,1] = true := by decide +kernel
private theorem pa_30_6 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,3,3,1,1] = true := by decide +kernel
private theorem pa_30_7 : NativeSuffix.sourceFor eval [3,3,3,3,3,3,3,3,2] = true := by decide +kernel
private theorem pa_30_8 : NativeSuffix.sourceFor eval [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck30 : prows30.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows30,List.all_cons,List.all_nil,pa_30_0,pa_30_1,pa_30_2,pa_30_3,pa_30_4,pa_30_5,pa_30_6,pa_30_7,pa_30_8,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
