import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows1 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck1 : prows1.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows2 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck2 : prows2.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
