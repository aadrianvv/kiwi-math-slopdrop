import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows7 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem pcheck7 : prows7.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]]
theorem pcheck8 : prows8.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,1,1]]
theorem pcheck9 : prows9.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows10 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2]]
theorem pcheck10 : prows10.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows11 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
private theorem pa_11_0 : NativeSuffix.sourceFor eval [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_11_1 : NativeSuffix.sourceFor eval [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem pcheck11 : prows11.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows11,List.all_cons,List.all_nil,pa_11_0,pa_11_1,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
