import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr68 : srows68.all targetOK = true := by decide +kernel

theorem tr69 : srows69.all targetOK = true := by decide +kernel

theorem tr70 : srows70.all targetOK = true := by decide +kernel

theorem tr71 : srows71.all targetOK = true := by decide +kernel

theorem slab_tr17 : slab17.all targetOK = true := by
  simp only [slab17,List.all_append,tr68,tr69,tr70,tr71,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
