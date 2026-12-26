import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows54 : List (List ℕ) := [[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
private theorem pa_54_0 : NativeSuffix.sourceFor eval [5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_54_1 : NativeSuffix.sourceFor eval [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_54_2 : NativeSuffix.sourceFor eval [5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck54 : prows54.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows54,List.all_cons,List.all_nil,pa_54_0,pa_54_1,pa_54_2,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
