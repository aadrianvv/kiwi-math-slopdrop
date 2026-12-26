import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem tr64_0 : targetOK [7,4,4,4,3,3,1] = true := by decide +kernel

private theorem tr64_1 : targetOK [7,4,4,4,4,1,1,1] = true := by decide +kernel

private theorem tr64_2 : targetOK [7,4,4,4,4,2,1] = true := by decide +kernel

private theorem tr64_3 : targetOK [7,4,4,4,4,3] = true := by decide +kernel

private theorem tr64_4 : targetOK [7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr64_5 : targetOK [7,5,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr64_6 : targetOK [7,5,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr64_7 : targetOK [7,5,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr64 : srows64.all targetOK = true := by
  simp only [srows64,List.all_cons,List.all_nil,tr64_0,tr64_1,tr64_2,tr64_3,tr64_4,tr64_5,tr64_6,tr64_7,Bool.and_true]

private theorem tr65_0 : targetOK [7,5,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr65_1 : targetOK [7,5,2,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr65_2 : targetOK [7,5,2,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr65_3 : targetOK [7,5,2,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr65_4 : targetOK [7,5,3,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr65_5 : targetOK [7,5,3,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr65_6 : targetOK [7,5,3,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr65_7 : targetOK [7,5,3,2,2,2,1,1,1,1,1] = true := by decide +kernel

theorem tr65 : srows65.all targetOK = true := by
  simp only [srows65,List.all_cons,List.all_nil,tr65_0,tr65_1,tr65_2,tr65_3,tr65_4,tr65_5,tr65_6,tr65_7,Bool.and_true]

theorem tr66 : srows66.all targetOK = true := by decide +kernel

theorem tr67 : srows67.all targetOK = true := by decide +kernel

theorem slab_tr16 : slab16.all targetOK = true := by
  simp only [slab16,List.all_append,tr64,tr65,tr66,tr67,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
