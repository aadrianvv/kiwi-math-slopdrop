import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
private theorem pa_0_0 : NativeSuffix.sourceFor eval [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_0_1 : NativeSuffix.sourceFor eval [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_0_2 : NativeSuffix.sourceFor eval [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_0_3 : NativeSuffix.sourceFor eval [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck0 : prows0.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows0,List.all_cons,List.all_nil,pa_0_0,pa_0_1,pa_0_2,pa_0_3,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
