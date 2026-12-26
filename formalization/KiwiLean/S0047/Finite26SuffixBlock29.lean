import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr116 : srows116.all targetOK = true := by decide +kernel

theorem tr117 : srows117.all targetOK = true := by decide +kernel

theorem tr118 : srows118.all targetOK = true := by decide +kernel

theorem tr119 : srows119.all targetOK = true := by decide +kernel

theorem slab_tr29 : slab29.all targetOK = true := by
  simp only [slab29,List.all_append,tr116,tr117,tr118,tr119,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
