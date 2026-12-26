import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr256 : srows256.all targetOK = true := by decide +kernel

theorem tr257 : srows257.all targetOK = true := by decide +kernel

theorem tr258 : srows258.all targetOK = true := by decide +kernel

theorem tr259 : srows259.all targetOK = true := by decide +kernel

theorem slab_tr64 : slab64.all targetOK = true := by
  simp only [slab64,List.all_append,tr256,tr257,tr258,tr259,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
