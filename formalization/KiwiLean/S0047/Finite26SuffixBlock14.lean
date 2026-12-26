import KiwiLean.S0047.Finite26SuffixSourcePack1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem tr56 : srows56.all targetOK = true := by decide +kernel

private theorem tr57_0 : targetOK [7,3,3,3,3,2,2,1,1,1] = true := by decide +kernel

private theorem tr57_1 : targetOK [7,3,3,3,3,2,2,2,1] = true := by decide +kernel

private theorem tr57_2 : targetOK [7,3,3,3,3,3,1,1,1,1] = true := by decide +kernel

private theorem tr57_3 : targetOK [7,3,3,3,3,3,2,1,1] = true := by decide +kernel

private theorem tr57_4 : targetOK [7,3,3,3,3,3,2,2] = true := by decide +kernel

private theorem tr57_5 : targetOK [7,3,3,3,3,3,3,1] = true := by decide +kernel

private theorem tr57_6 : targetOK [7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr57_7 : targetOK [7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr57 : srows57.all targetOK = true := by
  simp only [srows57,List.all_cons,List.all_nil,tr57_0,tr57_1,tr57_2,tr57_3,tr57_4,tr57_5,tr57_6,tr57_7,Bool.and_true]

private theorem tr58_0 : targetOK [7,4,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr58_1 : targetOK [7,4,2,2,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr58_2 : targetOK [7,4,2,2,2,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr58_3 : targetOK [7,4,2,2,2,2,2,1,1,1,1,1] = true := by decide +kernel

private theorem tr58_4 : targetOK [7,4,2,2,2,2,2,2,1,1,1] = true := by decide +kernel

private theorem tr58_5 : targetOK [7,4,2,2,2,2,2,2,2,1] = true := by decide +kernel

private theorem tr58_6 : targetOK [7,4,3,1,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr58_7 : targetOK [7,4,3,2,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

theorem tr58 : srows58.all targetOK = true := by
  simp only [srows58,List.all_cons,List.all_nil,tr58_0,tr58_1,tr58_2,tr58_3,tr58_4,tr58_5,tr58_6,tr58_7,Bool.and_true]

private theorem tr59_0 : targetOK [7,4,3,2,2,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr59_1 : targetOK [7,4,3,2,2,2,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr59_2 : targetOK [7,4,3,2,2,2,2,1,1,1,1] = true := by decide +kernel

private theorem tr59_3 : targetOK [7,4,3,2,2,2,2,2,1,1] = true := by decide +kernel

private theorem tr59_4 : targetOK [7,4,3,2,2,2,2,2,2] = true := by decide +kernel

private theorem tr59_5 : targetOK [7,4,3,3,1,1,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr59_6 : targetOK [7,4,3,3,2,1,1,1,1,1,1,1] = true := by decide +kernel

private theorem tr59_7 : targetOK [7,4,3,3,2,2,1,1,1,1,1] = true := by decide +kernel

theorem tr59 : srows59.all targetOK = true := by
  simp only [srows59,List.all_cons,List.all_nil,tr59_0,tr59_1,tr59_2,tr59_3,tr59_4,tr59_5,tr59_6,tr59_7,Bool.and_true]

theorem slab_tr14 : slab14.all targetOK = true := by
  simp only [slab14,List.all_append,tr56,tr57,tr58,tr59,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
