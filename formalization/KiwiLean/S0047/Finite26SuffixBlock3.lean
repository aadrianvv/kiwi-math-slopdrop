import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows12 : List (List ℕ) := [[5,5,4,4,3,3,1,1],[5,5,4,4,3,3,2],[5,5,4,4,4,1,1,1,1],[5,5,4,4,4,2,1,1],[5,5,4,4,4,2,2],[5,5,4,4,4,3,1],[5,5,4,4,4,4],[5,5,5,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : srows12.all sourceOK = true := by decide +kernel
private theorem tr12_0 : targetOK [5,5,4,4,3,3,1,1] = true := by decide +kernel
private theorem tr12_1 : targetOK [5,5,4,4,3,3,2] = true := by decide +kernel
private theorem tr12_2 : targetOK [5,5,4,4,4,1,1,1,1] = true := by decide +kernel
private theorem tr12_3 : targetOK [5,5,4,4,4,2,1,1] = true := by decide +kernel
private theorem tr12_4 : targetOK [5,5,4,4,4,2,2] = true := by decide +kernel
private theorem tr12_5 : targetOK [5,5,4,4,4,3,1] = true := by decide +kernel
private theorem tr12_6 : targetOK [5,5,4,4,4,4] = true := by decide +kernel
private theorem tr12_7 : targetOK [5,5,5,1,1,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
theorem tr12 : srows12.all targetOK = true := by
  simp only [srows12,List.all_cons,List.all_nil,tr12_0,tr12_1,tr12_2,tr12_3,tr12_4,tr12_5,tr12_6,tr12_7,Bool.and_true]
def srows13 : List (List ℕ) := [[5,5,5,2,1,1,1,1,1,1,1,1,1],[5,5,5,2,2,1,1,1,1,1,1,1],[5,5,5,2,2,2,1,1,1,1,1],[5,5,5,2,2,2,2,1,1,1],[5,5,5,2,2,2,2,2,1],[5,5,5,3,1,1,1,1,1,1,1,1],[5,5,5,3,2,1,1,1,1,1,1],[5,5,5,3,2,2,1,1,1,1]]
theorem src13 : srows13.all sourceOK = true := by decide +kernel
private theorem tr13_0 : targetOK [5,5,5,2,1,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr13_1 : targetOK [5,5,5,2,2,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr13_2 : targetOK [5,5,5,2,2,2,1,1,1,1,1] = true := by decide +kernel
private theorem tr13_3 : targetOK [5,5,5,2,2,2,2,1,1,1] = true := by decide +kernel
private theorem tr13_4 : targetOK [5,5,5,2,2,2,2,2,1] = true := by decide +kernel
private theorem tr13_5 : targetOK [5,5,5,3,1,1,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr13_6 : targetOK [5,5,5,3,2,1,1,1,1,1,1] = true := by decide +kernel
private theorem tr13_7 : targetOK [5,5,5,3,2,2,1,1,1,1] = true := by decide +kernel
theorem tr13 : srows13.all targetOK = true := by
  simp only [srows13,List.all_cons,List.all_nil,tr13_0,tr13_1,tr13_2,tr13_3,tr13_4,tr13_5,tr13_6,tr13_7,Bool.and_true]
def srows14 : List (List ℕ) := [[5,5,5,3,2,2,2,1,1],[5,5,5,3,2,2,2,2],[5,5,5,3,3,1,1,1,1,1],[5,5,5,3,3,2,1,1,1],[5,5,5,3,3,2,2,1],[5,5,5,3,3,3,1,1],[5,5,5,3,3,3,2],[5,5,5,4,1,1,1,1,1,1,1]]
theorem src14 : srows14.all sourceOK = true := by decide +kernel
private theorem tr14_0 : targetOK [5,5,5,3,2,2,2,1,1] = true := by decide +kernel
private theorem tr14_1 : targetOK [5,5,5,3,2,2,2,2] = true := by decide +kernel
private theorem tr14_2 : targetOK [5,5,5,3,3,1,1,1,1,1] = true := by decide +kernel
private theorem tr14_3 : targetOK [5,5,5,3,3,2,1,1,1] = true := by decide +kernel
private theorem tr14_4 : targetOK [5,5,5,3,3,2,2,1] = true := by decide +kernel
private theorem tr14_5 : targetOK [5,5,5,3,3,3,1,1] = true := by decide +kernel
private theorem tr14_6 : targetOK [5,5,5,3,3,3,2] = true := by decide +kernel
private theorem tr14_7 : targetOK [5,5,5,4,1,1,1,1,1,1,1] = true := by decide +kernel
theorem tr14 : srows14.all targetOK = true := by
  simp only [srows14,List.all_cons,List.all_nil,tr14_0,tr14_1,tr14_2,tr14_3,tr14_4,tr14_5,tr14_6,tr14_7,Bool.and_true]
def srows15 : List (List ℕ) := [[5,5,5,4,2,1,1,1,1,1],[5,5,5,4,2,2,1,1,1],[5,5,5,4,2,2,2,1],[5,5,5,4,3,1,1,1,1],[5,5,5,4,3,2,1,1],[5,5,5,4,3,2,2],[5,5,5,4,3,3,1],[5,5,5,4,4,1,1,1]]
theorem src15 : srows15.all sourceOK = true := by decide +kernel
private theorem tr15_0 : targetOK [5,5,5,4,2,1,1,1,1,1] = true := by decide +kernel
private theorem tr15_1 : targetOK [5,5,5,4,2,2,1,1,1] = true := by decide +kernel
private theorem tr15_2 : targetOK [5,5,5,4,2,2,2,1] = true := by decide +kernel
private theorem tr15_3 : targetOK [5,5,5,4,3,1,1,1,1] = true := by decide +kernel
private theorem tr15_4 : targetOK [5,5,5,4,3,2,1,1] = true := by decide +kernel
private theorem tr15_5 : targetOK [5,5,5,4,3,2,2] = true := by decide +kernel
private theorem tr15_6 : targetOK [5,5,5,4,3,3,1] = true := by decide +kernel
private theorem tr15_7 : targetOK [5,5,5,4,4,1,1,1] = true := by decide +kernel
theorem tr15 : srows15.all targetOK = true := by
  simp only [srows15,List.all_cons,List.all_nil,tr15_0,tr15_1,tr15_2,tr15_3,tr15_4,tr15_5,tr15_6,tr15_7,Bool.and_true]

def slab3 := srows12 ++ srows13 ++ srows14 ++ srows15
theorem slab_src3 : slab3.all sourceOK = true := by
  simp only [slab3,List.all_append,src12,src13,src14,src15,Bool.and_true]
theorem slab_tr3 : slab3.all targetOK = true := by
  simp only [slab3,List.all_append,tr12,tr13,tr14,tr15,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
