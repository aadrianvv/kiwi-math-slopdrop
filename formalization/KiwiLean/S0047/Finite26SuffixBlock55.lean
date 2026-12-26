import KiwiLean.S0047.Finite26SuffixSourcePack6

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr220 : srows220.all targetOK = true := by decide +kernel

theorem tr221 : srows221.all targetOK = true := by decide +kernel

theorem tr222 : srows222.all targetOK = true := by decide +kernel

theorem tr223 : srows223.all targetOK = true := by decide +kernel

theorem slab_tr55 : slab55.all targetOK = true := by
  simp only [slab55,List.all_append,tr220,tr221,tr222,tr223,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
