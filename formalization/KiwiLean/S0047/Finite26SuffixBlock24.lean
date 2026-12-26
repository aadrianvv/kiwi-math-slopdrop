import KiwiLean.S0047.Finite26SuffixSourcePack2

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr96 : srows96.all targetOK = true := by decide +kernel

theorem tr97 : srows97.all targetOK = true := by decide +kernel

theorem tr98 : srows98.all targetOK = true := by decide +kernel

theorem tr99 : srows99.all targetOK = true := by decide +kernel

theorem slab_tr24 : slab24.all targetOK = true := by
  simp only [slab24,List.all_append,tr96,tr97,tr98,tr99,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
