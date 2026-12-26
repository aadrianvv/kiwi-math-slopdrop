import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr196 : srows196.all targetOK = true := by decide +kernel

theorem tr197 : srows197.all targetOK = true := by decide +kernel

theorem tr198 : srows198.all targetOK = true := by decide +kernel

theorem tr199 : srows199.all targetOK = true := by decide +kernel

theorem slab_tr49 : slab49.all targetOK = true := by
  simp only [slab49,List.all_append,tr196,tr197,tr198,tr199,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
