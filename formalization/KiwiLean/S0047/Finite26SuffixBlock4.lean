import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem tr16_0 : targetOK [5,5,5,4,4,2,1] = true := by decide +kernel

private theorem tr16_1 : targetOK [5,5,5,4,4,3] = true := by decide +kernel

private theorem tr16_2 : targetOK [5,5,5,5,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr16_3 : targetOK [5,5,5,5,2,1,1,1,1] = true := by decide +kernel

private theorem tr16_4 : targetOK [5,5,5,5,2,2,1,1] = true := by decide +kernel

private theorem tr16_5 : targetOK [5,5,5,5,2,2,2] = true := by decide +kernel

private theorem tr16_6 : targetOK [5,5,5,5,3,1,1,1] = true := by decide +kernel

private theorem tr16_7 : targetOK [5,5,5,5,3,2,1] = true := by decide +kernel

theorem tr16 : srows16.all targetOK = true := by
  simp only [srows16,List.all_cons,List.all_nil,tr16_0,tr16_1,tr16_2,tr16_3,tr16_4,tr16_5,tr16_6,tr16_7,Bool.and_true]

theorem tr17 : srows17.all targetOK = true := by decide +kernel

private theorem tr18_0 : targetOK [6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr18_1 : targetOK [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr18_2 : targetOK [6,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr18_3 : targetOK [6,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr18_4 : targetOK [6,2,2,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr18_5 : targetOK [6,2,2,2,2,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr18_6 : targetOK [6,2,2,2,2,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr18_7 : targetOK [6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr18 : srows18.all targetOK = true := by
  simp only [srows18,List.all_cons,List.all_nil,tr18_0,tr18_1,tr18_2,tr18_3,tr18_4,tr18_5,tr18_6,tr18_7,Bool.and_true]

private theorem tr19_0 : targetOK [6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr19_1 : targetOK [6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr19_2 : targetOK [6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr19_3 : targetOK [6,3,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr19_4 : targetOK [6,3,2,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr19_5 : targetOK [6,3,2,2,2,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr19_6 : targetOK [6,3,2,2,2,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr19_7 : targetOK [6,3,2,2,2,2,2,2,2,2,1] = true := by decide +kernel

theorem tr19 : srows19.all targetOK = true := by
  simp only [srows19,List.all_cons,List.all_nil,tr19_0,tr19_1,tr19_2,tr19_3,tr19_4,tr19_5,tr19_6,tr19_7,Bool.and_true]

theorem slab_tr4 : slab4.all targetOK = true := by
  simp only [slab4,List.all_append,tr16,tr17,tr18,tr19,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
