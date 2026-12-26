import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr168 : srows168.all targetOK = true := by decide +kernel

theorem tr169 : srows169.all targetOK = true := by decide +kernel

theorem tr170 : srows170.all targetOK = true := by decide +kernel

theorem tr171 : srows171.all targetOK = true := by decide +kernel

theorem slab_tr42 : slab42.all targetOK = true := by
  simp only [slab42,List.all_append,tr168,tr169,tr170,tr171,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
