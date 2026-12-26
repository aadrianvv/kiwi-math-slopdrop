import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows0 : List (List ℕ) := [[5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,2,1,1,1,1,1,1,1],[5,4,4,2,2,2,2,1,1,1,1,1],[5,4,4,2,2,2,2,2,1,1,1],[5,4,4,2,2,2,2,2,2,1],[5,4,4,3,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : srows0.all sourceOK = true := by decide +kernel
private theorem tr0_0 : targetOK [5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr0_1 : targetOK [5,4,4,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr0_2 : targetOK [5,4,4,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr0_3 : targetOK [5,4,4,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr0_4 : targetOK [5,4,4,2,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem tr0_5 : targetOK [5,4,4,2,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem tr0_6 : targetOK [5,4,4,2,2,2,2,2,2,1] = true := by decide +kernel
private theorem tr0_7 : targetOK [5,4,4,3,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem tr0 : srows0.all targetOK = true := by
  simp only [srows0,List.all_cons,List.all_nil,tr0_0,tr0_1,tr0_2,tr0_3,tr0_4,tr0_5,tr0_6,tr0_7,Bool.and_true]
def srows1 : List (List ℕ) := [[5,4,4,3,2,1,1,1,1,1,1,1,1],[5,4,4,3,2,2,1,1,1,1,1,1],[5,4,4,3,2,2,2,1,1,1,1],[5,4,4,3,2,2,2,2,1,1],[5,4,4,3,2,2,2,2,2],[5,4,4,3,3,1,1,1,1,1,1,1],[5,4,4,3,3,2,1,1,1,1,1],[5,4,4,3,3,2,2,1,1,1]]
theorem src1 : srows1.all sourceOK = true := by decide +kernel
private theorem tr1_0 : targetOK [5,4,4,3,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr1_1 : targetOK [5,4,4,3,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr1_2 : targetOK [5,4,4,3,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem tr1_3 : targetOK [5,4,4,3,2,2,2,2,1,1] = true := by decide +kernel
private theorem tr1_4 : targetOK [5,4,4,3,2,2,2,2,2] = true := by decide +kernel
private theorem tr1_5 : targetOK [5,4,4,3,3,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr1_6 : targetOK [5,4,4,3,3,2,1,1,1,1,1] = true := by decide +kernel
private theorem tr1_7 : targetOK [5,4,4,3,3,2,2,1,1,1] = true := by decide +kernel
theorem tr1 : srows1.all targetOK = true := by
  simp only [srows1,List.all_cons,List.all_nil,tr1_0,tr1_1,tr1_2,tr1_3,tr1_4,tr1_5,tr1_6,tr1_7,Bool.and_true]
def srows2 : List (List ℕ) := [[5,4,4,3,3,2,2,2,1],[5,4,4,3,3,3,1,1,1,1],[5,4,4,3,3,3,2,1,1],[5,4,4,3,3,3,2,2],[5,4,4,3,3,3,3,1],[5,4,4,4,1,1,1,1,1,1,1,1,1],[5,4,4,4,2,1,1,1,1,1,1,1],[5,4,4,4,2,2,1,1,1,1,1]]
theorem src2 : srows2.all sourceOK = true := by decide +kernel
private theorem tr2_0 : targetOK [5,4,4,3,3,2,2,2,1] = true := by decide +kernel
private theorem tr2_1 : targetOK [5,4,4,3,3,3,1,1,1,1] = true := by decide +kernel
private theorem tr2_2 : targetOK [5,4,4,3,3,3,2,1,1] = true := by decide +kernel
private theorem tr2_3 : targetOK [5,4,4,3,3,3,2,2] = true := by decide +kernel
private theorem tr2_4 : targetOK [5,4,4,3,3,3,3,1] = true := by decide +kernel
private theorem tr2_5 : targetOK [5,4,4,4,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr2_6 : targetOK [5,4,4,4,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr2_7 : targetOK [5,4,4,4,2,2,1,1,1,1,1] = true := by decide +kernel
theorem tr2 : srows2.all targetOK = true := by
  simp only [srows2,List.all_cons,List.all_nil,tr2_0,tr2_1,tr2_2,tr2_3,tr2_4,tr2_5,tr2_6,tr2_7,Bool.and_true]
def srows3 : List (List ℕ) := [[5,4,4,4,2,2,2,1,1,1],[5,4,4,4,2,2,2,2,1],[5,4,4,4,3,1,1,1,1,1,1],[5,4,4,4,3,2,1,1,1,1],[5,4,4,4,3,2,2,1,1],[5,4,4,4,3,2,2,2],[5,4,4,4,3,3,1,1,1],[5,4,4,4,3,3,2,1]]
theorem src3 : srows3.all sourceOK = true := by decide +kernel
private theorem tr3_0 : targetOK [5,4,4,4,2,2,2,1,1,1] = true := by decide +kernel
private theorem tr3_1 : targetOK [5,4,4,4,2,2,2,2,1] = true := by decide +kernel
private theorem tr3_2 : targetOK [5,4,4,4,3,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr3_3 : targetOK [5,4,4,4,3,2,1,1,1,1] = true := by decide +kernel
private theorem tr3_4 : targetOK [5,4,4,4,3,2,2,1,1] = true := by decide +kernel
private theorem tr3_5 : targetOK [5,4,4,4,3,2,2,2] = true := by decide +kernel
private theorem tr3_6 : targetOK [5,4,4,4,3,3,1,1,1] = true := by decide +kernel
private theorem tr3_7 : targetOK [5,4,4,4,3,3,2,1] = true := by decide +kernel
theorem tr3 : srows3.all targetOK = true := by
  simp only [srows3,List.all_cons,List.all_nil,tr3_0,tr3_1,tr3_2,tr3_3,tr3_4,tr3_5,tr3_6,tr3_7,Bool.and_true]

def slab0 := srows0 ++ srows1 ++ srows2 ++ srows3
theorem slab_src0 : slab0.all sourceOK = true := by
  simp only [slab0,List.all_append,src0,src1,src2,src3,Bool.and_true]
theorem slab_tr0 : slab0.all targetOK = true := by
  simp only [slab0,List.all_append,tr0,tr1,tr2,tr3,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
