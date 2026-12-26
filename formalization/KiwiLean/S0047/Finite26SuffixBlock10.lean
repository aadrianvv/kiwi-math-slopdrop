import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr40 : srows40.all targetOK = true := by decide +kernel

private theorem tr41_0 : targetOK [6,5,5,5,3,1,1] = true := by decide +kernel

private theorem tr41_1 : targetOK [6,5,5,5,3,2] = true := by decide +kernel

private theorem tr41_2 : targetOK [6,5,5,5,4,1] = true := by decide +kernel

private theorem tr41_3 : targetOK [6,5,5,5,5] = true := by decide +kernel

private theorem tr41_4 : targetOK [6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr41_5 : targetOK [6,6,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr41_6 : targetOK [6,6,2,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr41_7 : targetOK [6,6,2,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr41 : srows41.all targetOK = true := by
  simp only [srows41,List.all_cons,List.all_nil,tr41_0,tr41_1,tr41_2,tr41_3,tr41_4,tr41_5,tr41_6,tr41_7,Bool.and_true]

private theorem tr42_0 : targetOK [6,6,2,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr42_1 : targetOK [6,6,2,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr42_2 : targetOK [6,6,2,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr42_3 : targetOK [6,6,2,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr42_4 : targetOK [6,6,3,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr42_5 : targetOK [6,6,3,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr42_6 : targetOK [6,6,3,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr42_7 : targetOK [6,6,3,2,2,2,1,1,1,1,1] = true := by decide +kernel

theorem tr42 : srows42.all targetOK = true := by
  simp only [srows42,List.all_cons,List.all_nil,tr42_0,tr42_1,tr42_2,tr42_3,tr42_4,tr42_5,tr42_6,tr42_7,Bool.and_true]

private theorem tr43_0 : targetOK [6,6,3,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr43_1 : targetOK [6,6,3,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr43_2 : targetOK [6,6,3,3,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr43_3 : targetOK [6,6,3,3,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr43_4 : targetOK [6,6,3,3,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr43_5 : targetOK [6,6,3,3,2,2,2,1,1] = true := by decide +kernel

private theorem tr43_6 : targetOK [6,6,3,3,2,2,2,2] = true := by decide +kernel

private theorem tr43_7 : targetOK [6,6,3,3,3,1,1,1,1,1] = true := by decide +kernel

theorem tr43 : srows43.all targetOK = true := by
  simp only [srows43,List.all_cons,List.all_nil,tr43_0,tr43_1,tr43_2,tr43_3,tr43_4,tr43_5,tr43_6,tr43_7,Bool.and_true]

theorem slab_tr10 : slab10.all targetOK = true := by
  simp only [slab10,List.all_append,tr40,tr41,tr42,tr43,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
