import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr200 : srows200.all targetOK = true := by decide +kernel

theorem tr201 : srows201.all targetOK = true := by decide +kernel

theorem tr202 : srows202.all targetOK = true := by decide +kernel

theorem tr203 : srows203.all targetOK = true := by decide +kernel

theorem slab_tr50 : slab50.all targetOK = true := by
  simp only [slab50,List.all_append,tr200,tr201,tr202,tr203,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
