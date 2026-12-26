import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem tr108_0 : targetOK [8,6,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr108_1 : targetOK [8,6,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr108_2 : targetOK [8,6,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr108_3 : targetOK [8,6,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr108_4 : targetOK [8,6,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr108_5 : targetOK [8,6,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr108_6 : targetOK [8,6,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr108_7 : targetOK [8,6,3,2,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr108 : srows108.all targetOK = true := by
  simp only [srows108,List.all_cons,List.all_nil,tr108_0,tr108_1,tr108_2,tr108_3,tr108_4,tr108_5,tr108_6,tr108_7,Bool.and_true]

theorem tr109 : srows109.all targetOK = true := by decide +kernel

theorem tr110 : srows110.all targetOK = true := by decide +kernel

theorem tr111 : srows111.all targetOK = true := by decide +kernel

theorem slab_tr27 : slab27.all targetOK = true := by
  simp only [slab27,List.all_append,tr108,tr109,tr110,tr111,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
