import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr244 : srows244.all targetOK = true := by decide +kernel

theorem tr245 : srows245.all targetOK = true := by decide +kernel

theorem tr246 : srows246.all targetOK = true := by decide +kernel

theorem tr247 : srows247.all targetOK = true := by decide +kernel

theorem slab_tr61 : slab61.all targetOK = true := by
  simp only [slab61,List.all_append,tr244,tr245,tr246,tr247,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
