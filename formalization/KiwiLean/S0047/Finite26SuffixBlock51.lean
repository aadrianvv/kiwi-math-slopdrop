import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr204 : srows204.all targetOK = true := by decide +kernel

theorem tr205 : srows205.all targetOK = true := by decide +kernel

theorem tr206 : srows206.all targetOK = true := by decide +kernel

theorem tr207 : srows207.all targetOK = true := by decide +kernel

theorem slab_tr51 : slab51.all targetOK = true := by
  simp only [slab51,List.all_append,tr204,tr205,tr206,tr207,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
