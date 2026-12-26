import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows8 : List (List ℕ) := [[5,5,3,3,3,2,2,2,1],[5,5,3,3,3,3,1,1,1,1],[5,5,3,3,3,3,2,1,1],[5,5,3,3,3,3,2,2],[5,5,3,3,3,3,3,1],[5,5,4,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,4,2,1,1,1,1,1,1,1,1,1,1],[5,5,4,2,2,1,1,1,1,1,1,1,1]]
theorem src8 : srows8.all sourceOK = true := by decide +kernel
private theorem tr8_0 : targetOK [5,5,3,3,3,2,2,2,1] = true := by decide +kernel
private theorem tr8_1 : targetOK [5,5,3,3,3,3,1,1,1,1] = true := by decide +kernel
private theorem tr8_2 : targetOK [5,5,3,3,3,3,2,1,1] = true := by decide +kernel
private theorem tr8_3 : targetOK [5,5,3,3,3,3,2,2] = true := by decide +kernel
private theorem tr8_4 : targetOK [5,5,3,3,3,3,3,1] = true := by decide +kernel
private theorem tr8_5 : targetOK [5,5,4,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr8_6 : targetOK [5,5,4,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr8_7 : targetOK [5,5,4,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem tr8 : srows8.all targetOK = true := by
  simp only [srows8,List.all_cons,List.all_nil,tr8_0,tr8_1,tr8_2,tr8_3,tr8_4,tr8_5,tr8_6,tr8_7,Bool.and_true]
def srows9 : List (List ℕ) := [[5,5,4,2,2,2,1,1,1,1,1,1],[5,5,4,2,2,2,2,1,1,1,1],[5,5,4,2,2,2,2,2,1,1],[5,5,4,2,2,2,2,2,2],[5,5,4,3,1,1,1,1,1,1,1,1,1],[5,5,4,3,2,1,1,1,1,1,1,1],[5,5,4,3,2,2,1,1,1,1,1],[5,5,4,3,2,2,2,1,1,1]]
theorem src9 : srows9.all sourceOK = true := by decide +kernel
private theorem tr9_0 : targetOK [5,5,4,2,2,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr9_1 : targetOK [5,5,4,2,2,2,2,1,1,1,1] = true := by decide +kernel
private theorem tr9_2 : targetOK [5,5,4,2,2,2,2,2,1,1] = true := by decide +kernel
private theorem tr9_3 : targetOK [5,5,4,2,2,2,2,2,2] = true := by decide +kernel
private theorem tr9_4 : targetOK [5,5,4,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr9_5 : targetOK [5,5,4,3,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr9_6 : targetOK [5,5,4,3,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem tr9_7 : targetOK [5,5,4,3,2,2,2,1,1,1] = true := by decide +kernel
theorem tr9 : srows9.all targetOK = true := by
  simp only [srows9,List.all_cons,List.all_nil,tr9_0,tr9_1,tr9_2,tr9_3,tr9_4,tr9_5,tr9_6,tr9_7,Bool.and_true]
def srows10 : List (List ℕ) := [[5,5,4,3,2,2,2,2,1],[5,5,4,3,3,1,1,1,1,1,1],[5,5,4,3,3,2,1,1,1,1],[5,5,4,3,3,2,2,1,1],[5,5,4,3,3,2,2,2],[5,5,4,3,3,3,1,1,1],[5,5,4,3,3,3,2,1],[5,5,4,3,3,3,3]]
theorem src10 : srows10.all sourceOK = true := by decide +kernel
private theorem tr10_0 : targetOK [5,5,4,3,2,2,2,2,1] = true := by decide +kernel
private theorem tr10_1 : targetOK [5,5,4,3,3,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr10_2 : targetOK [5,5,4,3,3,2,1,1,1,1] = true := by decide +kernel
private theorem tr10_3 : targetOK [5,5,4,3,3,2,2,1,1] = true := by decide +kernel
private theorem tr10_4 : targetOK [5,5,4,3,3,2,2,2] = true := by decide +kernel
private theorem tr10_5 : targetOK [5,5,4,3,3,3,1,1,1] = true := by decide +kernel
private theorem tr10_6 : targetOK [5,5,4,3,3,3,2,1] = true := by decide +kernel
private theorem tr10_7 : targetOK [5,5,4,3,3,3,3] = true := by decide +kernel
theorem tr10 : srows10.all targetOK = true := by
  simp only [srows10,List.all_cons,List.all_nil,tr10_0,tr10_1,tr10_2,tr10_3,tr10_4,tr10_5,tr10_6,tr10_7,Bool.and_true]
def srows11 : List (List ℕ) := [[5,5,4,4,1,1,1,1,1,1,1,1],[5,5,4,4,2,1,1,1,1,1,1],[5,5,4,4,2,2,1,1,1,1],[5,5,4,4,2,2,2,1,1],[5,5,4,4,2,2,2,2],[5,5,4,4,3,1,1,1,1,1],[5,5,4,4,3,2,1,1,1],[5,5,4,4,3,2,2,1]]
theorem src11 : srows11.all sourceOK = true := by decide +kernel
private theorem tr11_0 : targetOK [5,5,4,4,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr11_1 : targetOK [5,5,4,4,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr11_2 : targetOK [5,5,4,4,2,2,1,1,1,1] = true := by decide +kernel
private theorem tr11_3 : targetOK [5,5,4,4,2,2,2,1,1] = true := by decide +kernel
private theorem tr11_4 : targetOK [5,5,4,4,2,2,2,2] = true := by decide +kernel
private theorem tr11_5 : targetOK [5,5,4,4,3,1,1,1,1,1] = true := by decide +kernel
private theorem tr11_6 : targetOK [5,5,4,4,3,2,1,1,1] = true := by decide +kernel
private theorem tr11_7 : targetOK [5,5,4,4,3,2,2,1] = true := by decide +kernel
theorem tr11 : srows11.all targetOK = true := by
  simp only [srows11,List.all_cons,List.all_nil,tr11_0,tr11_1,tr11_2,tr11_3,tr11_4,tr11_5,tr11_6,tr11_7,Bool.and_true]

def slab2 := srows8 ++ srows9 ++ srows10 ++ srows11
theorem slab_src2 : slab2.all sourceOK = true := by
  simp only [slab2,List.all_append,src8,src9,src10,src11,Bool.and_true]
theorem slab_tr2 : slab2.all targetOK = true := by
  simp only [slab2,List.all_append,tr8,tr9,tr10,tr11,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
