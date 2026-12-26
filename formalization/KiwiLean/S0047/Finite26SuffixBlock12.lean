import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr48 : srows48.all targetOK = true := by decide +kernel

theorem tr49 : srows49.all targetOK = true := by decide +kernel

private theorem tr50_0 : targetOK [6,6,5,5,3,1] = true := by decide +kernel

private theorem tr50_1 : targetOK [6,6,5,5,4] = true := by decide +kernel

private theorem tr50_2 : targetOK [6,6,6,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr50_3 : targetOK [6,6,6,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr50_4 : targetOK [6,6,6,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr50_5 : targetOK [6,6,6,2,2,2,1,1] = true := by decide +kernel

private theorem tr50_6 : targetOK [6,6,6,2,2,2,2] = true := by decide +kernel

private theorem tr50_7 : targetOK [6,6,6,3,1,1,1,1,1] = true := by decide +kernel

theorem tr50 : srows50.all targetOK = true := by
  simp only [srows50,List.all_cons,List.all_nil,tr50_0,tr50_1,tr50_2,tr50_3,tr50_4,tr50_5,tr50_6,tr50_7,Bool.and_true]

theorem tr51 : srows51.all targetOK = true := by decide +kernel

theorem slab_tr12 : slab12.all targetOK = true := by
  simp only [slab12,List.all_append,tr48,tr49,tr50,tr51,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
