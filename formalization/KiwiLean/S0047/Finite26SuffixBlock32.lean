import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr128 : srows128.all targetOK = true := by decide +kernel

theorem tr129 : srows129.all targetOK = true := by decide +kernel

theorem tr130 : srows130.all targetOK = true := by decide +kernel

theorem tr131 : srows131.all targetOK = true := by decide +kernel

theorem slab_tr32 : slab32.all targetOK = true := by
  simp only [slab32,List.all_append,tr128,tr129,tr130,tr131,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
