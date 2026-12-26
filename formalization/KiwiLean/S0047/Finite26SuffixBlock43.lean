import KiwiLean.S0047.Finite26SuffixSourcePack4

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr172 : srows172.all targetOK = true := by decide +kernel

theorem tr173 : srows173.all targetOK = true := by decide +kernel

theorem tr174 : srows174.all targetOK = true := by decide +kernel

theorem tr175 : srows175.all targetOK = true := by decide +kernel

theorem slab_tr43 : slab43.all targetOK = true := by
  simp only [slab43,List.all_append,tr172,tr173,tr174,tr175,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
