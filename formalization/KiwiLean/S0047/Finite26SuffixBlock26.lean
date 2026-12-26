import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr104 : srows104.all targetOK = true := by decide +kernel

theorem tr105 : srows105.all targetOK = true := by decide +kernel

theorem tr106 : srows106.all targetOK = true := by decide +kernel

theorem tr107 : srows107.all targetOK = true := by decide +kernel

theorem slab_tr26 : slab26.all targetOK = true := by
  simp only [slab26,List.all_append,tr104,tr105,tr106,tr107,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
