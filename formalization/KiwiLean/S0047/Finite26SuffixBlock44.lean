import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr176 : srows176.all targetOK = true := by decide +kernel

theorem tr177 : srows177.all targetOK = true := by decide +kernel

theorem tr178 : srows178.all targetOK = true := by decide +kernel

theorem tr179 : srows179.all targetOK = true := by decide +kernel

theorem slab_tr44 : slab44.all targetOK = true := by
  simp only [slab44,List.all_append,tr176,tr177,tr178,tr179,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
