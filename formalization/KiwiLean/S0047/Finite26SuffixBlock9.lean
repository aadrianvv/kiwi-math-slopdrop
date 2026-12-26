import KiwiLean.S0047.Finite26SuffixSourcePack0

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr36 : srows36.all targetOK = true := by decide +kernel

theorem tr37 : srows37.all targetOK = true := by decide +kernel

theorem tr38 : srows38.all targetOK = true := by decide +kernel

theorem tr39 : srows39.all targetOK = true := by decide +kernel

theorem slab_tr9 : slab9.all targetOK = true := by
  simp only [slab9,List.all_append,tr36,tr37,tr38,tr39,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
