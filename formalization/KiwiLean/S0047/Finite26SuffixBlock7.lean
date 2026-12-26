import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr28 : srows28.all targetOK = true := by decide +kernel

private theorem tr29_0 : targetOK [6,4,4,3,3,3,3] = true := by decide +kernel

private theorem tr29_1 : targetOK [6,4,4,4,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr29_2 : targetOK [6,4,4,4,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr29_3 : targetOK [6,4,4,4,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr29_4 : targetOK [6,4,4,4,2,2,2,1,1] = true := by decide +kernel

private theorem tr29_5 : targetOK [6,4,4,4,2,2,2,2] = true := by decide +kernel

private theorem tr29_6 : targetOK [6,4,4,4,3,1,1,1,1,1] = true := by decide +kernel

private theorem tr29_7 : targetOK [6,4,4,4,3,2,1,1,1] = true := by decide +kernel

theorem tr29 : srows29.all targetOK = true := by
  simp only [srows29,List.all_cons,List.all_nil,tr29_0,tr29_1,tr29_2,tr29_3,tr29_4,tr29_5,tr29_6,tr29_7,Bool.and_true]

private theorem tr30_0 : targetOK [6,4,4,4,3,2,2,1] = true := by decide +kernel

private theorem tr30_1 : targetOK [6,4,4,4,3,3,1,1] = true := by decide +kernel

private theorem tr30_2 : targetOK [6,4,4,4,3,3,2] = true := by decide +kernel

private theorem tr30_3 : targetOK [6,4,4,4,4,1,1,1,1] = true := by decide +kernel

private theorem tr30_4 : targetOK [6,4,4,4,4,2,1,1] = true := by decide +kernel

private theorem tr30_5 : targetOK [6,4,4,4,4,2,2] = true := by decide +kernel

private theorem tr30_6 : targetOK [6,4,4,4,4,3,1] = true := by decide +kernel

private theorem tr30_7 : targetOK [6,4,4,4,4,4] = true := by decide +kernel

theorem tr30 : srows30.all targetOK = true := by
  simp only [srows30,List.all_cons,List.all_nil,tr30_0,tr30_1,tr30_2,tr30_3,tr30_4,tr30_5,tr30_6,tr30_7,Bool.and_true]

private theorem tr31_0 : targetOK [6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr31_1 : targetOK [6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr31_2 : targetOK [6,5,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr31_3 : targetOK [6,5,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr31_4 : targetOK [6,5,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr31_5 : targetOK [6,5,2,2,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr31_6 : targetOK [6,5,2,2,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr31_7 : targetOK [6,5,2,2,2,2,2,2,2,1] = true := by decide +kernel

theorem tr31 : srows31.all targetOK = true := by
  simp only [srows31,List.all_cons,List.all_nil,tr31_0,tr31_1,tr31_2,tr31_3,tr31_4,tr31_5,tr31_6,tr31_7,Bool.and_true]

theorem slab_tr7 : slab7.all targetOK = true := by
  simp only [slab7,List.all_append,tr28,tr29,tr30,tr31,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
