import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr208 : srows208.all targetOK = true := by decide +kernel

theorem tr209 : srows209.all targetOK = true := by decide +kernel

theorem tr210 : srows210.all targetOK = true := by decide +kernel

theorem tr211 : srows211.all targetOK = true := by decide +kernel

theorem slab_tr52 : slab52.all targetOK = true := by
  simp only [slab52,List.all_append,tr208,tr209,tr210,tr211,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
