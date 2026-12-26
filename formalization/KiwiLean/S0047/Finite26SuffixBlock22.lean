import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr88 : srows88.all targetOK = true := by decide +kernel

theorem tr89 : srows89.all targetOK = true := by decide +kernel

theorem tr90 : srows90.all targetOK = true := by decide +kernel

theorem tr91 : srows91.all targetOK = true := by decide +kernel

theorem slab_tr22 : slab22.all targetOK = true := by
  simp only [slab22,List.all_append,tr88,tr89,tr90,tr91,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
