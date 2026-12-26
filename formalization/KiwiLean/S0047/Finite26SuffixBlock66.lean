import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr264 : srows264.all targetOK = true := by decide +kernel

theorem tr265 : srows265.all targetOK = true := by decide +kernel

theorem tr266 : srows266.all targetOK = true := by decide +kernel

theorem tr267 : srows267.all targetOK = true := by decide +kernel

theorem slab_tr66 : slab66.all targetOK = true := by
  simp only [slab66,List.all_append,tr264,tr265,tr266,tr267,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
