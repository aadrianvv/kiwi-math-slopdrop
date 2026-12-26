import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr248 : srows248.all targetOK = true := by decide +kernel

theorem tr249 : srows249.all targetOK = true := by decide +kernel

theorem tr250 : srows250.all targetOK = true := by decide +kernel

theorem tr251 : srows251.all targetOK = true := by decide +kernel

theorem slab_tr62 : slab62.all targetOK = true := by
  simp only [slab62,List.all_append,tr248,tr249,tr250,tr251,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
