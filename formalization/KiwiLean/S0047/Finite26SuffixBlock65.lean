import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr260 : srows260.all targetOK = true := by decide +kernel

theorem tr261 : srows261.all targetOK = true := by decide +kernel

theorem tr262 : srows262.all targetOK = true := by decide +kernel

theorem tr263 : srows263.all targetOK = true := by decide +kernel

theorem slab_tr65 : slab65.all targetOK = true := by
  simp only [slab65,List.all_append,tr260,tr261,tr262,tr263,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
