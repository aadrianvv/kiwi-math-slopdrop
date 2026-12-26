import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr152 : srows152.all targetOK = true := by decide +kernel

theorem tr153 : srows153.all targetOK = true := by decide +kernel

theorem tr154 : srows154.all targetOK = true := by decide +kernel

private theorem tr155_0 : targetOK [9,9,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr155_1 : targetOK [9,9,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr155_2 : targetOK [9,9,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr155_3 : targetOK [9,9,2,2,2,1,1] = true := by decide +kernel

private theorem tr155_4 : targetOK [9,9,2,2,2,2] = true := by decide +kernel

private theorem tr155_5 : targetOK [9,9,3,1,1,1,1,1] = true := by decide +kernel

private theorem tr155_6 : targetOK [9,9,3,2,1,1,1] = true := by decide +kernel

private theorem tr155_7 : targetOK [9,9,3,2,2,1] = true := by decide +kernel

theorem tr155 : srows155.all targetOK = true := by
  simp only [srows155,List.all_cons,List.all_nil,tr155_0,tr155_1,tr155_2,tr155_3,tr155_4,tr155_5,tr155_6,tr155_7,Bool.and_true]

theorem slab_tr38 : slab38.all targetOK = true := by
  simp only [slab38,List.all_append,tr152,tr153,tr154,tr155,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
