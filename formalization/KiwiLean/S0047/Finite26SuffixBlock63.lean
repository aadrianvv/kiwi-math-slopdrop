import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr252 : srows252.all targetOK = true := by decide +kernel

theorem tr253 : srows253.all targetOK = true := by decide +kernel

theorem tr254 : srows254.all targetOK = true := by decide +kernel

theorem tr255 : srows255.all targetOK = true := by decide +kernel

theorem slab_tr63 : slab63.all targetOK = true := by
  simp only [slab63,List.all_append,tr252,tr253,tr254,tr255,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
