import KiwiLean.S0047.Finite26SuffixSourcePack3

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr136 : srows136.all targetOK = true := by decide +kernel

theorem tr137 : srows137.all targetOK = true := by decide +kernel

theorem tr138 : srows138.all targetOK = true := by decide +kernel

theorem tr139 : srows139.all targetOK = true := by decide +kernel

theorem slab_tr34 : slab34.all targetOK = true := by
  simp only [slab34,List.all_append,tr136,tr137,tr138,tr139,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
