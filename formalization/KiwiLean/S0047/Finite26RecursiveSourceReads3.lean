import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows5 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck5 : prows5.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows6 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem pcheck6 : prows6.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
