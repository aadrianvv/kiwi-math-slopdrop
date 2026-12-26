import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr236 : srows236.all targetOK = true := by decide +kernel

theorem tr237 : srows237.all targetOK = true := by decide +kernel

theorem tr238 : srows238.all targetOK = true := by decide +kernel

theorem tr239 : srows239.all targetOK = true := by decide +kernel

theorem slab_tr59 : slab59.all targetOK = true := by
  simp only [slab59,List.all_append,tr236,tr237,tr238,tr239,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
