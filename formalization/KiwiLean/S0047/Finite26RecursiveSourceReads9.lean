import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows18 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,2,2,1,1,1],[3,2,2,2,2,2,2,2,2,2,2,2,1]]
private theorem pa_18_0 : NativeSuffix.sourceFor eval [3,2,2,2,2,2,2,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_18_1 : NativeSuffix.sourceFor eval [3,2,2,2,2,2,2,2,2,2,2,2,1] = true := by decide +kernel
theorem pcheck18 : prows18.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows18,List.all_cons,List.all_nil,pa_18_0,pa_18_1,Bool.and_true]

def prows19 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck19 : prows19.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows20 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck20 : prows20.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
