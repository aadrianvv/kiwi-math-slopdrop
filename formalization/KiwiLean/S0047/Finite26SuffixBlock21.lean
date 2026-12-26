import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr84 : srows84.all targetOK = true := by decide +kernel

theorem tr85 : srows85.all targetOK = true := by decide +kernel

theorem tr86 : srows86.all targetOK = true := by decide +kernel

theorem tr87 : srows87.all targetOK = true := by decide +kernel

theorem slab_tr21 : slab21.all targetOK = true := by
  simp only [slab21,List.all_append,tr84,tr85,tr86,tr87,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
