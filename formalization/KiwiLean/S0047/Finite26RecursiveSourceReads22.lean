import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows35 : List (List ℕ) := [[4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,2,1,1]]
private theorem pa_35_0 : NativeSuffix.sourceFor eval [4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_35_1 : NativeSuffix.sourceFor eval [4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_35_2 : NativeSuffix.sourceFor eval [4,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_35_3 : NativeSuffix.sourceFor eval [4,2,2,2,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_35_4 : NativeSuffix.sourceFor eval [4,2,2,2,2,2,2,2,2,2,2,1,1] = true := by decide +kernel
theorem pcheck35 : prows35.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows35,List.all_cons,List.all_nil,pa_35_0,pa_35_1,pa_35_2,pa_35_3,pa_35_4,Bool.and_true]

def prows36 : List (List ℕ) := [[4,2,2,2,2,2,2,2,2,2,2,2]]
theorem pcheck36 : prows36.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows37 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck37 : prows37.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
