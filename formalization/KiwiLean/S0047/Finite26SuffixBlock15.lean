import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr60 : srows60.all targetOK = true := by decide +kernel

private theorem tr61_0 : targetOK [7,4,3,3,3,3,3] = true := by decide +kernel

private theorem tr61_1 : targetOK [7,4,4,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr61_2 : targetOK [7,4,4,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr61_3 : targetOK [7,4,4,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr61_4 : targetOK [7,4,4,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr61_5 : targetOK [7,4,4,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr61_6 : targetOK [7,4,4,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr61_7 : targetOK [7,4,4,3,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr61 : srows61.all targetOK = true := by
  simp only [srows61,List.all_cons,List.all_nil,tr61_0,tr61_1,tr61_2,tr61_3,tr61_4,tr61_5,tr61_6,tr61_7,Bool.and_true]

theorem tr62 : srows62.all targetOK = true := by decide +kernel

theorem tr63 : srows63.all targetOK = true := by decide +kernel

theorem slab_tr15 : slab15.all targetOK = true := by
  simp only [slab15,List.all_append,tr60,tr61,tr62,tr63,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
