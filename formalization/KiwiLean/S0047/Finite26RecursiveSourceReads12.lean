import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows23 : List (List ℕ) := [[3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,2,1,1]]
private theorem pa_23_0 : NativeSuffix.sourceFor eval [3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_23_1 : NativeSuffix.sourceFor eval [3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_23_2 : NativeSuffix.sourceFor eval [3,3,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_23_3 : NativeSuffix.sourceFor eval [3,3,2,2,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_23_4 : NativeSuffix.sourceFor eval [3,3,2,2,2,2,2,2,2,2,2,1,1] = true := by decide +kernel
theorem pcheck23 : prows23.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows23,List.all_cons,List.all_nil,pa_23_0,pa_23_1,pa_23_2,pa_23_3,pa_23_4,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
