import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows14 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck14 : prows14.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

def prows15 : List (List ℕ) := [[3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem pcheck15 : prows15.all (NativeSuffix.sourceFor eval) = true := by decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
