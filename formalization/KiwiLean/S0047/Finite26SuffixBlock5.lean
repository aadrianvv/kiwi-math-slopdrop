import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem tr20_0 : targetOK [6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr20_1 : targetOK [6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr20_2 : targetOK [6,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr20_3 : targetOK [6,3,3,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr20_4 : targetOK [6,3,3,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr20_5 : targetOK [6,3,3,2,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr20_6 : targetOK [6,3,3,2,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr20_7 : targetOK [6,3,3,2,2,2,2,2,2,2] = true := by decide +kernel

theorem tr20 : srows20.all targetOK = true := by
  simp only [srows20,List.all_cons,List.all_nil,tr20_0,tr20_1,tr20_2,tr20_3,tr20_4,tr20_5,tr20_6,tr20_7,Bool.and_true]

private theorem tr21_0 : targetOK [6,3,3,3,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr21_1 : targetOK [6,3,3,3,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr21_2 : targetOK [6,3,3,3,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr21_3 : targetOK [6,3,3,3,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr21_4 : targetOK [6,3,3,3,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr21_5 : targetOK [6,3,3,3,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr21_6 : targetOK [6,3,3,3,3,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr21_7 : targetOK [6,3,3,3,3,2,1,1,1,1,1,1] = true := by decide +kernel

theorem tr21 : srows21.all targetOK = true := by
  simp only [srows21,List.all_cons,List.all_nil,tr21_0,tr21_1,tr21_2,tr21_3,tr21_4,tr21_5,tr21_6,tr21_7,Bool.and_true]

private theorem tr22_0 : targetOK [6,3,3,3,3,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr22_1 : targetOK [6,3,3,3,3,2,2,2,1,1] = true := by decide +kernel

private theorem tr22_2 : targetOK [6,3,3,3,3,2,2,2,2] = true := by decide +kernel

private theorem tr22_3 : targetOK [6,3,3,3,3,3,1,1,1,1,1] = true := by decide +kernel

private theorem tr22_4 : targetOK [6,3,3,3,3,3,2,1,1,1] = true := by decide +kernel

private theorem tr22_5 : targetOK [6,3,3,3,3,3,2,2,1] = true := by decide +kernel

private theorem tr22_6 : targetOK [6,3,3,3,3,3,3,1,1] = true := by decide +kernel

private theorem tr22_7 : targetOK [6,3,3,3,3,3,3,2] = true := by decide +kernel

theorem tr22 : srows22.all targetOK = true := by
  simp only [srows22,List.all_cons,List.all_nil,tr22_0,tr22_1,tr22_2,tr22_3,tr22_4,tr22_5,tr22_6,tr22_7,Bool.and_true]

private theorem tr23_0 : targetOK [6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr23_1 : targetOK [6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr23_2 : targetOK [6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr23_3 : targetOK [6,4,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr23_4 : targetOK [6,4,2,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr23_5 : targetOK [6,4,2,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr23_6 : targetOK [6,4,2,2,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr23_7 : targetOK [6,4,2,2,2,2,2,2,2,1,1] = true := by decide +kernel

theorem tr23 : srows23.all targetOK = true := by
  simp only [srows23,List.all_cons,List.all_nil,tr23_0,tr23_1,tr23_2,tr23_3,tr23_4,tr23_5,tr23_6,tr23_7,Bool.and_true]

theorem slab_tr5 : slab5.all targetOK = true := by
  simp only [slab5,List.all_append,tr20,tr21,tr22,tr23,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
