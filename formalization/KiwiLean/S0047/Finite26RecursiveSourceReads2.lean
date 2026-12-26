import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows3 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck3 : prows3.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows4 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck4 : prows4.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
