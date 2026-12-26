import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr164 : srows164.all targetOK = true := by decide +kernel

theorem tr165 : srows165.all targetOK = true := by decide +kernel

theorem tr166 : srows166.all targetOK = true := by decide +kernel

theorem tr167 : srows167.all targetOK = true := by decide +kernel

theorem slab_tr41 : slab41.all targetOK = true := by
  simp only [slab41,List.all_append,tr164,tr165,tr166,tr167,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
