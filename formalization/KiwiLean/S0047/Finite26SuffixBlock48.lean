import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr192 : srows192.all targetOK = true := by decide +kernel

theorem tr193 : srows193.all targetOK = true := by decide +kernel

theorem tr194 : srows194.all targetOK = true := by decide +kernel

theorem tr195 : srows195.all targetOK = true := by decide +kernel

theorem slab_tr48 : slab48.all targetOK = true := by
  simp only [slab48,List.all_append,tr192,tr193,tr194,tr195,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
