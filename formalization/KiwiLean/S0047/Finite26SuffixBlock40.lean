import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr160 : srows160.all targetOK = true := by decide +kernel

theorem tr161 : srows161.all targetOK = true := by decide +kernel

theorem tr162 : srows162.all targetOK = true := by decide +kernel

theorem tr163 : srows163.all targetOK = true := by decide +kernel

theorem slab_tr40 : slab40.all targetOK = true := by
  simp only [slab40,List.all_append,tr160,tr161,tr162,tr163,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
