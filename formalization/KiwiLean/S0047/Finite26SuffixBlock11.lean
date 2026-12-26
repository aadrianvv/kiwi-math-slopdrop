import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem tr44_0 : targetOK [6,6,3,3,3,2,1,1,1] = true := by decide +kernel

private theorem tr44_1 : targetOK [6,6,3,3,3,2,2,1] = true := by decide +kernel

private theorem tr44_2 : targetOK [6,6,3,3,3,3,1,1] = true := by decide +kernel

private theorem tr44_3 : targetOK [6,6,3,3,3,3,2] = true := by decide +kernel

private theorem tr44_4 : targetOK [6,6,4,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr44_5 : targetOK [6,6,4,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr44_6 : targetOK [6,6,4,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr44_7 : targetOK [6,6,4,2,2,2,1,1,1,1] = true := by decide +kernel

theorem tr44 : srows44.all targetOK = true := by
  simp only [srows44,List.all_cons,List.all_nil,tr44_0,tr44_1,tr44_2,tr44_3,tr44_4,tr44_5,tr44_6,tr44_7,Bool.and_true]

theorem tr45 : srows45.all targetOK = true := by decide +kernel

theorem tr46 : srows46.all targetOK = true := by decide +kernel

theorem tr47 : srows47.all targetOK = true := by decide +kernel

theorem slab_tr11 : slab11.all targetOK = true := by
  simp only [slab11,List.all_append,tr44,tr45,tr46,tr47,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
