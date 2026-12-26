import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem tr24_0 : targetOK [6,4,2,2,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr24_1 : targetOK [6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr24_2 : targetOK [6,4,3,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr24_3 : targetOK [6,4,3,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr24_4 : targetOK [6,4,3,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr24_5 : targetOK [6,4,3,2,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr24_6 : targetOK [6,4,3,2,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr24_7 : targetOK [6,4,3,2,2,2,2,2,2,1] = true := by decide +kernel

theorem tr24 : srows24.all targetOK = true := by
  simp only [srows24,List.all_cons,List.all_nil,tr24_0,tr24_1,tr24_2,tr24_3,tr24_4,tr24_5,tr24_6,tr24_7,Bool.and_true]

private theorem tr25_0 : targetOK [6,4,3,3,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr25_1 : targetOK [6,4,3,3,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr25_2 : targetOK [6,4,3,3,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr25_3 : targetOK [6,4,3,3,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr25_4 : targetOK [6,4,3,3,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr25_5 : targetOK [6,4,3,3,2,2,2,2,2] = true := by decide +kernel

private theorem tr25_6 : targetOK [6,4,3,3,3,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr25_7 : targetOK [6,4,3,3,3,2,1,1,1,1,1] = true := by decide +kernel

theorem tr25 : srows25.all targetOK = true := by
  simp only [srows25,List.all_cons,List.all_nil,tr25_0,tr25_1,tr25_2,tr25_3,tr25_4,tr25_5,tr25_6,tr25_7,Bool.and_true]

private theorem tr26_0 : targetOK [6,4,3,3,3,2,2,1,1,1] = true := by decide +kernel

private theorem tr26_1 : targetOK [6,4,3,3,3,2,2,2,1] = true := by decide +kernel

private theorem tr26_2 : targetOK [6,4,3,3,3,3,1,1,1,1] = true := by decide +kernel

private theorem tr26_3 : targetOK [6,4,3,3,3,3,2,1,1] = true := by decide +kernel

private theorem tr26_4 : targetOK [6,4,3,3,3,3,2,2] = true := by decide +kernel

private theorem tr26_5 : targetOK [6,4,3,3,3,3,3,1] = true := by decide +kernel

private theorem tr26_6 : targetOK [6,4,4,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr26_7 : targetOK [6,4,4,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr26 : srows26.all targetOK = true := by
  simp only [srows26,List.all_cons,List.all_nil,tr26_0,tr26_1,tr26_2,tr26_3,tr26_4,tr26_5,tr26_6,tr26_7,Bool.and_true]

private theorem tr27_0 : targetOK [6,4,4,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr27_1 : targetOK [6,4,4,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr27_2 : targetOK [6,4,4,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr27_3 : targetOK [6,4,4,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr27_4 : targetOK [6,4,4,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr27_5 : targetOK [6,4,4,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr27_6 : targetOK [6,4,4,3,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr27_7 : targetOK [6,4,4,3,2,2,1,1,1,1,1] = true := by decide +kernel

theorem tr27 : srows27.all targetOK = true := by
  simp only [srows27,List.all_cons,List.all_nil,tr27_0,tr27_1,tr27_2,tr27_3,tr27_4,tr27_5,tr27_6,tr27_7,Bool.and_true]

theorem slab_tr6 : slab6.all targetOK = true := by
  simp only [slab6,List.all_append,tr24,tr25,tr26,tr27,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
