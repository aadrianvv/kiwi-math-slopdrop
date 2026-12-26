import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr52 : srows52.all targetOK = true := by decide +kernel

theorem tr53 : srows53.all targetOK = true := by decide +kernel

theorem tr54 : srows54.all targetOK = true := by decide +kernel

theorem tr55 : srows55.all targetOK = true := by decide +kernel

theorem slab_tr13 : slab13.all targetOK = true := by
  simp only [slab13,List.all_append,tr52,tr53,tr54,tr55,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
