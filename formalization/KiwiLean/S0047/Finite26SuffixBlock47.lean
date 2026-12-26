import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr188 : srows188.all targetOK = true := by decide +kernel

theorem tr189 : srows189.all targetOK = true := by decide +kernel

theorem tr190 : srows190.all targetOK = true := by decide +kernel

theorem tr191 : srows191.all targetOK = true := by decide +kernel

theorem slab_tr47 : slab47.all targetOK = true := by
  simp only [slab47,List.all_append,tr188,tr189,tr190,tr191,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
