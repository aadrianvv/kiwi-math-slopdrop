import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows39 : List (List ℕ) := [[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,1,1,1,1,1,1,1]]
private theorem pa_39_0 : NativeSuffix.sourceFor eval [4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_39_1 : NativeSuffix.sourceFor eval [4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_39_2 : NativeSuffix.sourceFor eval [4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_39_3 : NativeSuffix.sourceFor eval [4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_39_4 : NativeSuffix.sourceFor eval [4,3,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck39 : prows39.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows39,List.all_cons,List.all_nil,pa_39_0,pa_39_1,pa_39_2,pa_39_3,pa_39_4,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
