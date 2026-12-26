import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows4 : List (List ℕ) := [[5,4,4,4,3,3,3],[5,4,4,4,4,1,1,1,1,1],[5,4,4,4,4,2,1,1,1],[5,4,4,4,4,2,2,1],[5,4,4,4,4,3,1,1],[5,4,4,4,4,3,2],[5,4,4,4,4,4,1],[5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : srows4.all sourceOK = true := by decide +kernel
private theorem tr4_0 : targetOK [5,4,4,4,3,3,3] = true := by decide +kernel
private theorem tr4_1 : targetOK [5,4,4,4,4,1,1,1,1,1] = true := by decide +kernel
private theorem tr4_2 : targetOK [5,4,4,4,4,2,1,1,1] = true := by decide +kernel
private theorem tr4_3 : targetOK [5,4,4,4,4,2,2,1] = true := by decide +kernel
private theorem tr4_4 : targetOK [5,4,4,4,4,3,1,1] = true := by decide +kernel
private theorem tr4_5 : targetOK [5,4,4,4,4,3,2] = true := by decide +kernel
private theorem tr4_6 : targetOK [5,4,4,4,4,4,1] = true := by decide +kernel
private theorem tr4_7 : targetOK [5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem tr4 : srows4.all targetOK = true := by
  simp only [srows4,List.all_cons,List.all_nil,tr4_0,tr4_1,tr4_2,tr4_3,tr4_4,tr4_5,tr4_6,tr4_7,Bool.and_true]
def srows5 : List (List ℕ) := [[5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,2,1,1,1,1,1,1],[5,5,2,2,2,2,2,2,1,1,1,1],[5,5,2,2,2,2,2,2,2,1,1],[5,5,2,2,2,2,2,2,2,2]]
theorem src5 : srows5.all sourceOK = true := by decide +kernel
private theorem tr5_0 : targetOK [5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr5_1 : targetOK [5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr5_2 : targetOK [5,5,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr5_3 : targetOK [5,5,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr5_4 : targetOK [5,5,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr5_5 : targetOK [5,5,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem tr5_6 : targetOK [5,5,2,2,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem tr5_7 : targetOK [5,5,2,2,2,2,2,2,2,2] = true := by decide +kernel
theorem tr5 : srows5.all targetOK = true := by
  simp only [srows5,List.all_cons,List.all_nil,tr5_0,tr5_1,tr5_2,tr5_3,tr5_4,tr5_5,tr5_6,tr5_7,Bool.and_true]
def srows6 : List (List ℕ) := [[5,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,1,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,2,1,1,1,1,1,1,1],[5,5,3,2,2,2,2,1,1,1,1,1],[5,5,3,2,2,2,2,2,1,1,1],[5,5,3,2,2,2,2,2,2,1],[5,5,3,3,1,1,1,1,1,1,1,1,1,1]]
theorem src6 : srows6.all sourceOK = true := by decide +kernel
private theorem tr6_0 : targetOK [5,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr6_1 : targetOK [5,5,3,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr6_2 : targetOK [5,5,3,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr6_3 : targetOK [5,5,3,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr6_4 : targetOK [5,5,3,2,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem tr6_5 : targetOK [5,5,3,2,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem tr6_6 : targetOK [5,5,3,2,2,2,2,2,2,1] = true := by decide +kernel
private theorem tr6_7 : targetOK [5,5,3,3,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem tr6 : srows6.all targetOK = true := by
  simp only [srows6,List.all_cons,List.all_nil,tr6_0,tr6_1,tr6_2,tr6_3,tr6_4,tr6_5,tr6_6,tr6_7,Bool.and_true]
def srows7 : List (List ℕ) := [[5,5,3,3,2,1,1,1,1,1,1,1,1],[5,5,3,3,2,2,1,1,1,1,1,1],[5,5,3,3,2,2,2,1,1,1,1],[5,5,3,3,2,2,2,2,1,1],[5,5,3,3,2,2,2,2,2],[5,5,3,3,3,1,1,1,1,1,1,1],[5,5,3,3,3,2,1,1,1,1,1],[5,5,3,3,3,2,2,1,1,1]]
theorem src7 : srows7.all sourceOK = true := by decide +kernel
private theorem tr7_0 : targetOK [5,5,3,3,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr7_1 : targetOK [5,5,3,3,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr7_2 : targetOK [5,5,3,3,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem tr7_3 : targetOK [5,5,3,3,2,2,2,2,1,1] = true := by decide +kernel
private theorem tr7_4 : targetOK [5,5,3,3,2,2,2,2,2] = true := by decide +kernel
private theorem tr7_5 : targetOK [5,5,3,3,3,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr7_6 : targetOK [5,5,3,3,3,2,1,1,1,1,1] = true := by decide +kernel
private theorem tr7_7 : targetOK [5,5,3,3,3,2,2,1,1,1] = true := by decide +kernel
theorem tr7 : srows7.all targetOK = true := by
  simp only [srows7,List.all_cons,List.all_nil,tr7_0,tr7_1,tr7_2,tr7_3,tr7_4,tr7_5,tr7_6,tr7_7,Bool.and_true]

def slab1 := srows4 ++ srows5 ++ srows6 ++ srows7
theorem slab_src1 : slab1.all sourceOK = true := by
  simp only [slab1,List.all_append,src4,src5,src6,src7,Bool.and_true]
theorem slab_tr1 : slab1.all targetOK = true := by
  simp only [slab1,List.all_append,tr4,tr5,tr6,tr7,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
