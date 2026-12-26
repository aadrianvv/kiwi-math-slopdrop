import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr156 : srows156.all targetOK = true := by decide +kernel

theorem tr157 : srows157.all targetOK = true := by decide +kernel

theorem tr158 : srows158.all targetOK = true := by decide +kernel

theorem tr159 : srows159.all targetOK = true := by decide +kernel

theorem slab_tr39 : slab39.all targetOK = true := by
  simp only [slab39,List.all_append,tr156,tr157,tr158,tr159,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
