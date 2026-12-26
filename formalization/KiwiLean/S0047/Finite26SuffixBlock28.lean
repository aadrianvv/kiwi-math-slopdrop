import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr112 : srows112.all targetOK = true := by decide +kernel

theorem tr113 : srows113.all targetOK = true := by decide +kernel

theorem tr114 : srows114.all targetOK = true := by decide +kernel

private theorem tr115_0 : targetOK [8,6,6,6] = true := by decide +kernel

private theorem tr115_1 : targetOK [8,7,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr115_2 : targetOK [8,7,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr115_3 : targetOK [8,7,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr115_4 : targetOK [8,7,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr115_5 : targetOK [8,7,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr115_6 : targetOK [8,7,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr115_7 : targetOK [8,7,3,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr115 : srows115.all targetOK = true := by
  simp only [srows115,List.all_cons,List.all_nil,tr115_0,tr115_1,tr115_2,tr115_3,tr115_4,tr115_5,tr115_6,tr115_7,Bool.and_true]

theorem slab_tr28 : slab28.all targetOK = true := by
  simp only [slab28,List.all_append,tr112,tr113,tr114,tr115,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
