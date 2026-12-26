import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr268 : srows268.all targetOK = true := by decide +kernel

theorem slab_tr67 : slab67.all targetOK = true := by
  exact tr268

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
