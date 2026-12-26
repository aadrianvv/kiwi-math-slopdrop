import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr80 : srows80.all targetOK = true := by decide +kernel

theorem tr81 : srows81.all targetOK = true := by decide +kernel

private theorem tr82_0 : targetOK [7,6,6,6,1] = true := by decide +kernel

private theorem tr82_1 : targetOK [7,7,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr82_2 : targetOK [7,7,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr82_3 : targetOK [7,7,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr82_4 : targetOK [7,7,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr82_5 : targetOK [7,7,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr82_6 : targetOK [7,7,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr82_7 : targetOK [7,7,2,2,2,2,2,2] = true := by decide +kernel

theorem tr82 : srows82.all targetOK = true := by
  simp only [srows82,List.all_cons,List.all_nil,tr82_0,tr82_1,tr82_2,tr82_3,tr82_4,tr82_5,tr82_6,tr82_7,Bool.and_true]

private theorem tr83_0 : targetOK [7,7,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr83_1 : targetOK [7,7,3,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr83_2 : targetOK [7,7,3,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr83_3 : targetOK [7,7,3,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr83_4 : targetOK [7,7,3,2,2,2,2,1] = true := by decide +kernel

private theorem tr83_5 : targetOK [7,7,3,3,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr83_6 : targetOK [7,7,3,3,2,1,1,1,1] = true := by decide +kernel

private theorem tr83_7 : targetOK [7,7,3,3,2,2,1,1] = true := by decide +kernel

theorem tr83 : srows83.all targetOK = true := by
  simp only [srows83,List.all_cons,List.all_nil,tr83_0,tr83_1,tr83_2,tr83_3,tr83_4,tr83_5,tr83_6,tr83_7,Bool.and_true]

theorem slab_tr20 : slab20.all targetOK = true := by
  simp only [slab20,List.all_append,tr80,tr81,tr82,tr83,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
