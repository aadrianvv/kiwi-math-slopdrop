import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr180 : srows180.all targetOK = true := by decide +kernel

theorem tr181 : srows181.all targetOK = true := by decide +kernel

theorem tr182 : srows182.all targetOK = true := by decide +kernel

theorem tr183 : srows183.all targetOK = true := by decide +kernel

theorem slab_tr45 : slab45.all targetOK = true := by
  simp only [slab45,List.all_append,tr180,tr181,tr182,tr183,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
