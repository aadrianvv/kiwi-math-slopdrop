import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows16 : List (List ℕ) := [[3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
private theorem pa_16_0 : NativeSuffix.sourceFor eval [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_16_1 : NativeSuffix.sourceFor eval [3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck16 : prows16.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows16,List.all_cons,List.all_nil,pa_16_0,pa_16_1,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
