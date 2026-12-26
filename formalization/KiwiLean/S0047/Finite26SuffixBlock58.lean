import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr232 : srows232.all targetOK = true := by decide +kernel

theorem tr233 : srows233.all targetOK = true := by decide +kernel

theorem tr234 : srows234.all targetOK = true := by decide +kernel

theorem tr235 : srows235.all targetOK = true := by decide +kernel

theorem slab_tr58 : slab58.all targetOK = true := by
  simp only [slab58,List.all_append,tr232,tr233,tr234,tr235,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
