import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows34 : List (List ℕ) := [[4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
private theorem pa_34_0 : NativeSuffix.sourceFor eval [4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_34_1 : NativeSuffix.sourceFor eval [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck34 : prows34.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows34,List.all_cons,List.all_nil,pa_34_0,pa_34_1,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
