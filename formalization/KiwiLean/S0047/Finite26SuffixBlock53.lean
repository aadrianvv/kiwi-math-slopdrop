import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr212 : srows212.all targetOK = true := by decide +kernel

theorem tr213 : srows213.all targetOK = true := by decide +kernel

theorem tr214 : srows214.all targetOK = true := by decide +kernel

theorem tr215 : srows215.all targetOK = true := by decide +kernel

theorem slab_tr53 : slab53.all targetOK = true := by
  simp only [slab53,List.all_append,tr212,tr213,tr214,tr215,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
