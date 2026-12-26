import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr240 : srows240.all targetOK = true := by decide +kernel

theorem tr241 : srows241.all targetOK = true := by decide +kernel

theorem tr242 : srows242.all targetOK = true := by decide +kernel

theorem tr243 : srows243.all targetOK = true := by decide +kernel

theorem slab_tr60 : slab60.all targetOK = true := by
  simp only [slab60,List.all_append,tr240,tr241,tr242,tr243,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
