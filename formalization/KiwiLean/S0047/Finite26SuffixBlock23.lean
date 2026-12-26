import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr92 : srows92.all targetOK = true := by decide +kernel

theorem tr93 : srows93.all targetOK = true := by decide +kernel

theorem tr94 : srows94.all targetOK = true := by decide +kernel

theorem tr95 : srows95.all targetOK = true := by decide +kernel

theorem slab_tr23 : slab23.all targetOK = true := by
  simp only [slab23,List.all_append,tr92,tr93,tr94,tr95,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
