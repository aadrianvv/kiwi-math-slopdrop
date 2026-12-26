import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr148 : srows148.all targetOK = true := by decide +kernel

theorem tr149 : srows149.all targetOK = true := by decide +kernel

theorem tr150 : srows150.all targetOK = true := by decide +kernel

private theorem tr151_0 : targetOK [9,7,7,1,1,1] = true := by decide +kernel

private theorem tr151_1 : targetOK [9,7,7,2,1] = true := by decide +kernel

private theorem tr151_2 : targetOK [9,7,7,3] = true := by decide +kernel

private theorem tr151_3 : targetOK [9,8,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr151_4 : targetOK [9,8,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr151_5 : targetOK [9,8,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr151_6 : targetOK [9,8,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr151_7 : targetOK [9,8,2,2,2,2,1] = true := by decide +kernel

theorem tr151 : srows151.all targetOK = true := by
  simp only [srows151,List.all_cons,List.all_nil,tr151_0,tr151_1,tr151_2,tr151_3,tr151_4,tr151_5,tr151_6,tr151_7,Bool.and_true]

theorem slab_tr37 : slab37.all targetOK = true := by
  simp only [slab37,List.all_append,tr148,tr149,tr150,tr151,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
