import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr124 : srows124.all targetOK = true := by decide +kernel

theorem tr125 : srows125.all targetOK = true := by decide +kernel

theorem tr126 : srows126.all targetOK = true := by decide +kernel

theorem tr127 : srows127.all targetOK = true := by decide +kernel

theorem slab_tr31 : slab31.all targetOK = true := by
  simp only [slab31,List.all_append,tr124,tr125,tr126,tr127,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
