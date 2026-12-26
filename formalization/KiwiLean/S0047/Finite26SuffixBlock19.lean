import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr76 : srows76.all targetOK = true := by decide +kernel

theorem tr77 : srows77.all targetOK = true := by decide +kernel

theorem tr78 : srows78.all targetOK = true := by decide +kernel

theorem tr79 : srows79.all targetOK = true := by decide +kernel

theorem slab_tr19 : slab19.all targetOK = true := by
  simp only [slab19,List.all_append,tr76,tr77,tr78,tr79,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
