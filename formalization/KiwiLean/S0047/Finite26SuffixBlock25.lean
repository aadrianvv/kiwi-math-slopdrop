import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr100 : srows100.all targetOK = true := by decide +kernel

private theorem tr101_0 : targetOK [8,5,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr101_1 : targetOK [8,5,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr101_2 : targetOK [8,5,2,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr101_3 : targetOK [8,5,2,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr101_4 : targetOK [8,5,2,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr101_5 : targetOK [8,5,3,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr101_6 : targetOK [8,5,3,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr101_7 : targetOK [8,5,3,2,2,1,1,1,1,1,1] = true := by decide +kernel

theorem tr101 : srows101.all targetOK = true := by
  simp only [srows101,List.all_cons,List.all_nil,tr101_0,tr101_1,tr101_2,tr101_3,tr101_4,tr101_5,tr101_6,tr101_7,Bool.and_true]

theorem tr102 : srows102.all targetOK = true := by decide +kernel

theorem tr103 : srows103.all targetOK = true := by decide +kernel

theorem slab_tr25 : slab25.all targetOK = true := by
  simp only [slab25,List.all_append,tr100,tr101,tr102,tr103,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
