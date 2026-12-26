import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows31 : List (List ℕ) := [[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck31 : prows31.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows32 : List (List ℕ) := [[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck32 : prows32.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows33 : List (List ℕ) := [[4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck33 : prows33.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
