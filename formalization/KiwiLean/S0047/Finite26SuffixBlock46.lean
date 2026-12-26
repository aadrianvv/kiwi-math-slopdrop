import KiwiLean.S0047.Finite26SuffixSourcePack5

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr184 : srows184.all targetOK = true := by decide +kernel

theorem tr185 : srows185.all targetOK = true := by decide +kernel

theorem tr186 : srows186.all targetOK = true := by decide +kernel

theorem tr187 : srows187.all targetOK = true := by decide +kernel

theorem slab_tr46 : slab46.all targetOK = true := by
  simp only [slab46,List.all_append,tr184,tr185,tr186,tr187,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
