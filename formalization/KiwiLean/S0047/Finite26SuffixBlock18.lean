import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr72 : srows72.all targetOK = true := by decide +kernel

private theorem tr73_0 : targetOK [7,5,5,5,3,1] = true := by decide +kernel

private theorem tr73_1 : targetOK [7,5,5,5,4] = true := by decide +kernel

private theorem tr73_2 : targetOK [7,6,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr73_3 : targetOK [7,6,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr73_4 : targetOK [7,6,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr73_5 : targetOK [7,6,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr73_6 : targetOK [7,6,2,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr73_7 : targetOK [7,6,2,2,2,2,2,1,1,1] = true := by decide +kernel

theorem tr73 : srows73.all targetOK = true := by
  simp only [srows73,List.all_cons,List.all_nil,tr73_0,tr73_1,tr73_2,tr73_3,tr73_4,tr73_5,tr73_6,tr73_7,Bool.and_true]

private theorem tr74_0 : targetOK [7,6,2,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr74_1 : targetOK [7,6,3,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr74_2 : targetOK [7,6,3,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr74_3 : targetOK [7,6,3,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr74_4 : targetOK [7,6,3,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr74_5 : targetOK [7,6,3,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr74_6 : targetOK [7,6,3,2,2,2,2,2] = true := by decide +kernel

private theorem tr74_7 : targetOK [7,6,3,3,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr74 : srows74.all targetOK = true := by
  simp only [srows74,List.all_cons,List.all_nil,tr74_0,tr74_1,tr74_2,tr74_3,tr74_4,tr74_5,tr74_6,tr74_7,Bool.and_true]

theorem tr75 : srows75.all targetOK = true := by decide +kernel

theorem slab_tr18 : slab18.all targetOK = true := by
  simp only [slab18,List.all_append,tr72,tr73,tr74,tr75,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
