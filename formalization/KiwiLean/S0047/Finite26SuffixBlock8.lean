import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem tr32_0 : targetOK [6,5,3,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr32_1 : targetOK [6,5,3,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr32_2 : targetOK [6,5,3,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr32_3 : targetOK [6,5,3,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr32_4 : targetOK [6,5,3,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr32_5 : targetOK [6,5,3,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr32_6 : targetOK [6,5,3,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr32_7 : targetOK [6,5,3,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr32 : srows32.all targetOK = true := by
  simp only [srows32,List.all_cons,List.all_nil,tr32_0,tr32_1,tr32_2,tr32_3,tr32_4,tr32_5,tr32_6,tr32_7,Bool.and_true]

theorem tr33 : srows33.all targetOK = true := by decide +kernel

private theorem tr34_0 : targetOK [6,5,3,3,3,3,1,1,1] = true := by decide +kernel

private theorem tr34_1 : targetOK [6,5,3,3,3,3,2,1] = true := by decide +kernel

private theorem tr34_2 : targetOK [6,5,3,3,3,3,3] = true := by decide +kernel

private theorem tr34_3 : targetOK [6,5,4,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr34_4 : targetOK [6,5,4,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr34_5 : targetOK [6,5,4,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr34_6 : targetOK [6,5,4,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr34_7 : targetOK [6,5,4,2,2,2,2,1,1,1] = true := by decide +kernel

theorem tr34 : srows34.all targetOK = true := by
  simp only [srows34,List.all_cons,List.all_nil,tr34_0,tr34_1,tr34_2,tr34_3,tr34_4,tr34_5,tr34_6,tr34_7,Bool.and_true]

theorem tr35 : srows35.all targetOK = true := by decide +kernel

theorem slab_tr8 : slab8.all targetOK = true := by
  simp only [slab8,List.all_append,tr32,tr33,tr34,tr35,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
