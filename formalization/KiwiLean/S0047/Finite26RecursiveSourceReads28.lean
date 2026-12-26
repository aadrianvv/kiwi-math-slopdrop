import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows43 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck43 : prows43.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows44 : List (List ℕ) := [[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,1,1,1,1,1,1,1,1]]
private theorem pa_44_0 : NativeSuffix.sourceFor eval [4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_44_1 : NativeSuffix.sourceFor eval [4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_44_2 : NativeSuffix.sourceFor eval [4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_44_3 : NativeSuffix.sourceFor eval [4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_44_4 : NativeSuffix.sourceFor eval [4,4,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck44 : prows44.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows44,List.all_cons,List.all_nil,pa_44_0,pa_44_1,pa_44_2,pa_44_3,pa_44_4,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
