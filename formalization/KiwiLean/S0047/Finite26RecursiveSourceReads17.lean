import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows28 : List (List ℕ) := [[3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,2,1,1,1,1]]
private theorem pa_28_0 : NativeSuffix.sourceFor eval [3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_28_1 : NativeSuffix.sourceFor eval [3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_28_2 : NativeSuffix.sourceFor eval [3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_28_3 : NativeSuffix.sourceFor eval [3,3,3,3,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_28_4 : NativeSuffix.sourceFor eval [3,3,3,3,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_28_5 : NativeSuffix.sourceFor eval [3,3,3,3,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
theorem pcheck28 : prows28.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows28,List.all_cons,List.all_nil,pa_28_0,pa_28_1,pa_28_2,pa_28_3,pa_28_4,pa_28_5,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
