import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr216 : srows216.all targetOK = true := by decide +kernel

theorem tr217 : srows217.all targetOK = true := by decide +kernel

theorem tr218 : srows218.all targetOK = true := by decide +kernel

theorem tr219 : srows219.all targetOK = true := by decide +kernel

theorem slab_tr54 : slab54.all targetOK = true := by
  simp only [slab54,List.all_append,tr216,tr217,tr218,tr219,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
