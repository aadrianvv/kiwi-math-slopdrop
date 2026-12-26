import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr120 : srows120.all targetOK = true := by decide +kernel

private theorem tr121_0 : targetOK [8,7,7,3,1] = true := by decide +kernel

private theorem tr121_1 : targetOK [8,7,7,4] = true := by decide +kernel

private theorem tr121_2 : targetOK [8,8,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr121_3 : targetOK [8,8,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr121_4 : targetOK [8,8,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr121_5 : targetOK [8,8,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr121_6 : targetOK [8,8,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr121_7 : targetOK [8,8,2,2,2,2,2] = true := by decide +kernel

theorem tr121 : srows121.all targetOK = true := by
  simp only [srows121,List.all_cons,List.all_nil,tr121_0,tr121_1,tr121_2,tr121_3,tr121_4,tr121_5,tr121_6,tr121_7,Bool.and_true]

theorem tr122 : srows122.all targetOK = true := by decide +kernel

theorem tr123 : srows123.all targetOK = true := by decide +kernel

theorem slab_tr30 : slab30.all targetOK = true := by
  simp only [slab30,List.all_append,tr120,tr121,tr122,tr123,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
