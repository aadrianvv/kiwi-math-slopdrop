import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr224 : srows224.all targetOK = true := by decide +kernel

theorem tr225 : srows225.all targetOK = true := by decide +kernel

theorem tr226 : srows226.all targetOK = true := by decide +kernel

theorem tr227 : srows227.all targetOK = true := by decide +kernel

theorem slab_tr56 : slab56.all targetOK = true := by
  simp only [slab56,List.all_append,tr224,tr225,tr226,tr227,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
