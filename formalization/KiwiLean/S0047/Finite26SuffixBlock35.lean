import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr140 : srows140.all targetOK = true := by decide +kernel

private theorem tr141_0 : targetOK [9,5,5,5,2] = true := by decide +kernel

private theorem tr141_1 : targetOK [9,6,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr141_2 : targetOK [9,6,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr141_3 : targetOK [9,6,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr141_4 : targetOK [9,6,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr141_5 : targetOK [9,6,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr141_6 : targetOK [9,6,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr141_7 : targetOK [9,6,3,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr141 : srows141.all targetOK = true := by
  simp only [srows141,List.all_cons,List.all_nil,tr141_0,tr141_1,tr141_2,tr141_3,tr141_4,tr141_5,tr141_6,tr141_7,Bool.and_true]

theorem tr142 : srows142.all targetOK = true := by decide +kernel

theorem tr143 : srows143.all targetOK = true := by decide +kernel

theorem slab_tr35 : slab35.all targetOK = true := by
  simp only [slab35,List.all_append,tr140,tr141,tr142,tr143,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
