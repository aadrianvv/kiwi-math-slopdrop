import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr144 : srows144.all targetOK = true := by decide +kernel

theorem tr145 : srows145.all targetOK = true := by decide +kernel

theorem tr146 : srows146.all targetOK = true := by decide +kernel

private theorem tr147_0 : targetOK [9,7,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr147_1 : targetOK [9,7,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr147_2 : targetOK [9,7,2,2,2,2,2] = true := by decide +kernel

private theorem tr147_3 : targetOK [9,7,3,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr147_4 : targetOK [9,7,3,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr147_5 : targetOK [9,7,3,2,2,1,1,1] = true := by decide +kernel

private theorem tr147_6 : targetOK [9,7,3,2,2,2,1] = true := by decide +kernel

private theorem tr147_7 : targetOK [9,7,3,3,1,1,1,1] = true := by decide +kernel

theorem tr147 : srows147.all targetOK = true := by
  simp only [srows147,List.all_cons,List.all_nil,tr147_0,tr147_1,tr147_2,tr147_3,tr147_4,tr147_5,tr147_6,tr147_7,Bool.and_true]

theorem slab_tr36 : slab36.all targetOK = true := by
  simp only [slab36,List.all_append,tr144,tr145,tr146,tr147,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
