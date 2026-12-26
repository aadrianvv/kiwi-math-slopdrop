import KiwiLean.S0047.Finite26RecursiveSourceOracle
import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def prows45 : List (List ℕ) := [[4,4,2,2,2,2,2,2,1,1,1,1,1,1],[4,4,2,2,2,2,2,2,2,1,1,1,1],[4,4,2,2,2,2,2,2,2,2,1,1],[4,4,2,2,2,2,2,2,2,2,2],[4,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,2,1,1,1,1,1],[4,4,3,2,2,2,2,2,2,1,1,1],[4,4,3,2,2,2,2,2,2,2,1]]
private theorem pa_45_0 : NativeSuffix.sourceFor eval [4,4,2,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_45_1 : NativeSuffix.sourceFor eval [4,4,2,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem pa_45_2 : NativeSuffix.sourceFor eval [4,4,2,2,2,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem pa_45_3 : NativeSuffix.sourceFor eval [4,4,2,2,2,2,2,2,2,2,2] = true := by decide +kernel
private theorem pa_45_4 : NativeSuffix.sourceFor eval [4,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_45_5 : NativeSuffix.sourceFor eval [4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_45_6 : NativeSuffix.sourceFor eval [4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_45_7 : NativeSuffix.sourceFor eval [4,4,3,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_45_8 : NativeSuffix.sourceFor eval [4,4,3,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem pa_45_9 : NativeSuffix.sourceFor eval [4,4,3,2,2,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem pa_45_10 : NativeSuffix.sourceFor eval [4,4,3,2,2,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem pa_45_11 : NativeSuffix.sourceFor eval [4,4,3,2,2,2,2,2,2,2,1] = true := by decide +kernel
theorem pcheck45 : prows45.all (NativeSuffix.sourceFor eval) = true := by
  simp only [prows45,List.all_cons,List.all_nil,pa_45_0,pa_45_1,pa_45_2,pa_45_3,pa_45_4,pa_45_5,pa_45_6,pa_45_7,pa_45_8,pa_45_9,pa_45_10,pa_45_11,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
