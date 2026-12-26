import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr228 : srows228.all targetOK = true := by decide +kernel

theorem tr229 : srows229.all targetOK = true := by decide +kernel

theorem tr230 : srows230.all targetOK = true := by decide +kernel

theorem tr231 : srows231.all targetOK = true := by decide +kernel

theorem slab_tr57 : slab57.all targetOK = true := by
  simp only [slab57,List.all_append,tr228,tr229,tr230,tr231,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
