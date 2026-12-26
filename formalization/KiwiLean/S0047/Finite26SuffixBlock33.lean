import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr132 : srows132.all targetOK = true := by decide +kernel

theorem tr133 : srows133.all targetOK = true := by decide +kernel

theorem tr134 : srows134.all targetOK = true := by decide +kernel

theorem tr135 : srows135.all targetOK = true := by decide +kernel

theorem slab_tr33 : slab33.all targetOK = true := by
  simp only [slab33,List.all_append,tr132,tr133,tr134,tr135,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
