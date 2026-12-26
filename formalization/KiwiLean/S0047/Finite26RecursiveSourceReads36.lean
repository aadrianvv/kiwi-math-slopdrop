import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows55 : List (List ℕ) := [[5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,2,1,1,1],[5,2,2,2,2,2,2,2,2,2,2,1]]
private theorem pa_55_0 : NativeSuffix.sourceFor eval [5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_55_1 : NativeSuffix.sourceFor eval [5,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_55_2 : NativeSuffix.sourceFor eval [5,2,2,2,2,2,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_55_3 : NativeSuffix.sourceFor eval [5,2,2,2,2,2,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_55_4 : NativeSuffix.sourceFor eval [5,2,2,2,2,2,2,2,2,2,2,1] = true := by decide +kernel
theorem pcheck55 : prows55.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows55,List.all_cons,List.all_nil,pa_55_0,pa_55_1,pa_55_2,pa_55_3,pa_55_4,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
