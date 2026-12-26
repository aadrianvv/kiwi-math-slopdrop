import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows48 : List (List ℕ) := [[6,6,5,3,1,1,1,1,1,1],[6,6,5,3,2,1,1,1,1],[6,6,5,3,2,2,1,1],[6,6,5,3,2,2,2],[6,6,5,3,3,1,1,1],[6,6,5,3,3,2,1],[6,6,5,3,3,3],[6,6,5,4,1,1,1,1,1]]

theorem src48 : srows48.all sourceOK = true := by decide +kernel

def srows49 : List (List ℕ) := [[6,6,5,4,2,1,1,1],[6,6,5,4,2,2,1],[6,6,5,4,3,1,1],[6,6,5,4,3,2],[6,6,5,4,4,1],[6,6,5,5,1,1,1,1],[6,6,5,5,2,1,1],[6,6,5,5,2,2]]

theorem src49 : srows49.all sourceOK = true := by decide +kernel

def srows50 : List (List ℕ) := [[6,6,5,5,3,1],[6,6,5,5,4],[6,6,6,1,1,1,1,1,1,1,1],[6,6,6,2,1,1,1,1,1,1],[6,6,6,2,2,1,1,1,1],[6,6,6,2,2,2,1,1],[6,6,6,2,2,2,2],[6,6,6,3,1,1,1,1,1]]

theorem src50 : srows50.all sourceOK = true := by decide +kernel

def srows51 : List (List ℕ) := [[6,6,6,3,2,1,1,1],[6,6,6,3,2,2,1],[6,6,6,3,3,1,1],[6,6,6,3,3,2],[6,6,6,4,1,1,1,1],[6,6,6,4,2,1,1],[6,6,6,4,2,2],[6,6,6,4,3,1]]

theorem src51 : srows51.all sourceOK = true := by decide +kernel

def slab12 := srows48 ++ srows49 ++ srows50 ++ srows51

theorem slab_src12 : slab12.all sourceOK = true := by
  simp only [slab12,List.all_append,src48,src49,src50,src51,Bool.and_true]

def srows52 : List (List ℕ) := [[6,6,6,4,4],[6,6,6,5,1,1,1],[6,6,6,5,2,1],[6,6,6,5,3],[6,6,6,6,1,1],[6,6,6,6,2],[7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src52 : srows52.all sourceOK = true := by decide +kernel

def srows53 : List (List ℕ) := [[7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,2,1,1,1,1,1],[7,2,2,2,2,2,2,2,2,1,1,1],[7,2,2,2,2,2,2,2,2,2,1]]

theorem src53 : srows53.all sourceOK = true := by decide +kernel

def srows54 : List (List ℕ) := [[7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,2,1,1,1,1,1,1],[7,3,2,2,2,2,2,2,1,1,1,1],[7,3,2,2,2,2,2,2,2,1,1]]

theorem src54 : srows54.all sourceOK = true := by decide +kernel

def srows55 : List (List ℕ) := [[7,3,2,2,2,2,2,2,2,2],[7,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,2,1,1,1,1,1,1,1],[7,3,3,2,2,2,2,1,1,1,1,1],[7,3,3,2,2,2,2,2,1,1,1],[7,3,3,2,2,2,2,2,2,1]]

theorem src55 : srows55.all sourceOK = true := by decide +kernel

def slab13 := srows52 ++ srows53 ++ srows54 ++ srows55

theorem slab_src13 : slab13.all sourceOK = true := by
  simp only [slab13,List.all_append,src52,src53,src54,src55,Bool.and_true]

def srows56 : List (List ℕ) := [[7,3,3,3,1,1,1,1,1,1,1,1,1,1],[7,3,3,3,2,1,1,1,1,1,1,1,1],[7,3,3,3,2,2,1,1,1,1,1,1],[7,3,3,3,2,2,2,1,1,1,1],[7,3,3,3,2,2,2,2,1,1],[7,3,3,3,2,2,2,2,2],[7,3,3,3,3,1,1,1,1,1,1,1],[7,3,3,3,3,2,1,1,1,1,1]]

theorem src56 : srows56.all sourceOK = true := by decide +kernel

def srows57 : List (List ℕ) := [[7,3,3,3,3,2,2,1,1,1],[7,3,3,3,3,2,2,2,1],[7,3,3,3,3,3,1,1,1,1],[7,3,3,3,3,3,2,1,1],[7,3,3,3,3,3,2,2],[7,3,3,3,3,3,3,1],[7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src57 : srows57.all sourceOK = true := by decide +kernel

def srows58 : List (List ℕ) := [[7,4,2,2,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,2,1,1,1,1,1,1,1,1,1],[7,4,2,2,2,2,1,1,1,1,1,1,1],[7,4,2,2,2,2,2,1,1,1,1,1],[7,4,2,2,2,2,2,2,1,1,1],[7,4,2,2,2,2,2,2,2,1],[7,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,3,2,1,1,1,1,1,1,1,1,1,1]]

theorem src58 : srows58.all sourceOK = true := by decide +kernel

def srows59 : List (List ℕ) := [[7,4,3,2,2,1,1,1,1,1,1,1,1],[7,4,3,2,2,2,1,1,1,1,1,1],[7,4,3,2,2,2,2,1,1,1,1],[7,4,3,2,2,2,2,2,1,1],[7,4,3,2,2,2,2,2,2],[7,4,3,3,1,1,1,1,1,1,1,1,1],[7,4,3,3,2,1,1,1,1,1,1,1],[7,4,3,3,2,2,1,1,1,1,1]]

theorem src59 : srows59.all sourceOK = true := by decide +kernel

def slab14 := srows56 ++ srows57 ++ srows58 ++ srows59

theorem slab_src14 : slab14.all sourceOK = true := by
  simp only [slab14,List.all_append,src56,src57,src58,src59,Bool.and_true]

def srows60 : List (List ℕ) := [[7,4,3,3,2,2,2,1,1,1],[7,4,3,3,2,2,2,2,1],[7,4,3,3,3,1,1,1,1,1,1],[7,4,3,3,3,2,1,1,1,1],[7,4,3,3,3,2,2,1,1],[7,4,3,3,3,2,2,2],[7,4,3,3,3,3,1,1,1],[7,4,3,3,3,3,2,1]]

theorem src60 : srows60.all sourceOK = true := by decide +kernel

def srows61 : List (List ℕ) := [[7,4,3,3,3,3,3],[7,4,4,1,1,1,1,1,1,1,1,1,1,1],[7,4,4,2,1,1,1,1,1,1,1,1,1],[7,4,4,2,2,1,1,1,1,1,1,1],[7,4,4,2,2,2,1,1,1,1,1],[7,4,4,2,2,2,2,1,1,1],[7,4,4,2,2,2,2,2,1],[7,4,4,3,1,1,1,1,1,1,1,1]]

theorem src61 : srows61.all sourceOK = true := by decide +kernel

def srows62 : List (List ℕ) := [[7,4,4,3,2,1,1,1,1,1,1],[7,4,4,3,2,2,1,1,1,1],[7,4,4,3,2,2,2,1,1],[7,4,4,3,2,2,2,2],[7,4,4,3,3,1,1,1,1,1],[7,4,4,3,3,2,1,1,1],[7,4,4,3,3,2,2,1],[7,4,4,3,3,3,1,1]]

theorem src62 : srows62.all sourceOK = true := by decide +kernel

def srows63 : List (List ℕ) := [[7,4,4,3,3,3,2],[7,4,4,4,1,1,1,1,1,1,1],[7,4,4,4,2,1,1,1,1,1],[7,4,4,4,2,2,1,1,1],[7,4,4,4,2,2,2,1],[7,4,4,4,3,1,1,1,1],[7,4,4,4,3,2,1,1],[7,4,4,4,3,2,2]]

theorem src63 : srows63.all sourceOK = true := by decide +kernel

def slab15 := srows60 ++ srows61 ++ srows62 ++ srows63

theorem slab_src15 : slab15.all sourceOK = true := by
  simp only [slab15,List.all_append,src60,src61,src62,src63,Bool.and_true]

def srows64 : List (List ℕ) := [[7,4,4,4,3,3,1],[7,4,4,4,4,1,1,1],[7,4,4,4,4,2,1],[7,4,4,4,4,3],[7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,2,1,1,1,1,1,1,1,1]]

theorem src64 : srows64.all sourceOK = true := by decide +kernel

def srows65 : List (List ℕ) := [[7,5,2,2,2,2,1,1,1,1,1,1],[7,5,2,2,2,2,2,1,1,1,1],[7,5,2,2,2,2,2,2,1,1],[7,5,2,2,2,2,2,2,2],[7,5,3,1,1,1,1,1,1,1,1,1,1,1],[7,5,3,2,1,1,1,1,1,1,1,1,1],[7,5,3,2,2,1,1,1,1,1,1,1],[7,5,3,2,2,2,1,1,1,1,1]]

theorem src65 : srows65.all sourceOK = true := by decide +kernel

def srows66 : List (List ℕ) := [[7,5,3,2,2,2,2,1,1,1],[7,5,3,2,2,2,2,2,1],[7,5,3,3,1,1,1,1,1,1,1,1],[7,5,3,3,2,1,1,1,1,1,1],[7,5,3,3,2,2,1,1,1,1],[7,5,3,3,2,2,2,1,1],[7,5,3,3,2,2,2,2],[7,5,3,3,3,1,1,1,1,1]]

theorem src66 : srows66.all sourceOK = true := by decide +kernel

def srows67 : List (List ℕ) := [[7,5,3,3,3,2,1,1,1],[7,5,3,3,3,2,2,1],[7,5,3,3,3,3,1,1],[7,5,3,3,3,3,2],[7,5,4,1,1,1,1,1,1,1,1,1,1],[7,5,4,2,1,1,1,1,1,1,1,1],[7,5,4,2,2,1,1,1,1,1,1],[7,5,4,2,2,2,1,1,1,1]]

theorem src67 : srows67.all sourceOK = true := by decide +kernel

def slab16 := srows64 ++ srows65 ++ srows66 ++ srows67

theorem slab_src16 : slab16.all sourceOK = true := by
  simp only [slab16,List.all_append,src64,src65,src66,src67,Bool.and_true]

def srows68 : List (List ℕ) := [[7,5,4,2,2,2,2,1,1],[7,5,4,2,2,2,2,2],[7,5,4,3,1,1,1,1,1,1,1],[7,5,4,3,2,1,1,1,1,1],[7,5,4,3,2,2,1,1,1],[7,5,4,3,2,2,2,1],[7,5,4,3,3,1,1,1,1],[7,5,4,3,3,2,1,1]]

theorem src68 : srows68.all sourceOK = true := by decide +kernel

def srows69 : List (List ℕ) := [[7,5,4,3,3,2,2],[7,5,4,3,3,3,1],[7,5,4,4,1,1,1,1,1,1],[7,5,4,4,2,1,1,1,1],[7,5,4,4,2,2,1,1],[7,5,4,4,2,2,2],[7,5,4,4,3,1,1,1],[7,5,4,4,3,2,1]]

theorem src69 : srows69.all sourceOK = true := by decide +kernel

def srows70 : List (List ℕ) := [[7,5,4,4,3,3],[7,5,4,4,4,1,1],[7,5,4,4,4,2],[7,5,5,1,1,1,1,1,1,1,1,1],[7,5,5,2,1,1,1,1,1,1,1],[7,5,5,2,2,1,1,1,1,1],[7,5,5,2,2,2,1,1,1],[7,5,5,2,2,2,2,1]]

theorem src70 : srows70.all sourceOK = true := by decide +kernel

def srows71 : List (List ℕ) := [[7,5,5,3,1,1,1,1,1,1],[7,5,5,3,2,1,1,1,1],[7,5,5,3,2,2,1,1],[7,5,5,3,2,2,2],[7,5,5,3,3,1,1,1],[7,5,5,3,3,2,1],[7,5,5,3,3,3],[7,5,5,4,1,1,1,1,1]]

theorem src71 : srows71.all sourceOK = true := by decide +kernel

def slab17 := srows68 ++ srows69 ++ srows70 ++ srows71

theorem slab_src17 : slab17.all sourceOK = true := by
  simp only [slab17,List.all_append,src68,src69,src70,src71,Bool.and_true]

def srows72 : List (List ℕ) := [[7,5,5,4,2,1,1,1],[7,5,5,4,2,2,1],[7,5,5,4,3,1,1],[7,5,5,4,3,2],[7,5,5,4,4,1],[7,5,5,5,1,1,1,1],[7,5,5,5,2,1,1],[7,5,5,5,2,2]]

theorem src72 : srows72.all sourceOK = true := by decide +kernel

def srows73 : List (List ℕ) := [[7,5,5,5,3,1],[7,5,5,5,4],[7,6,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,2,1,1,1,1,1,1,1,1,1],[7,6,2,2,2,1,1,1,1,1,1,1],[7,6,2,2,2,2,1,1,1,1,1],[7,6,2,2,2,2,2,1,1,1]]

theorem src73 : srows73.all sourceOK = true := by decide +kernel

def srows74 : List (List ℕ) := [[7,6,2,2,2,2,2,2,1],[7,6,3,1,1,1,1,1,1,1,1,1,1],[7,6,3,2,1,1,1,1,1,1,1,1],[7,6,3,2,2,1,1,1,1,1,1],[7,6,3,2,2,2,1,1,1,1],[7,6,3,2,2,2,2,1,1],[7,6,3,2,2,2,2,2],[7,6,3,3,1,1,1,1,1,1,1]]

theorem src74 : srows74.all sourceOK = true := by decide +kernel

def srows75 : List (List ℕ) := [[7,6,3,3,2,1,1,1,1,1],[7,6,3,3,2,2,1,1,1],[7,6,3,3,2,2,2,1],[7,6,3,3,3,1,1,1,1],[7,6,3,3,3,2,1,1],[7,6,3,3,3,2,2],[7,6,3,3,3,3,1],[7,6,4,1,1,1,1,1,1,1,1,1]]

theorem src75 : srows75.all sourceOK = true := by decide +kernel

def slab18 := srows72 ++ srows73 ++ srows74 ++ srows75

theorem slab_src18 : slab18.all sourceOK = true := by
  simp only [slab18,List.all_append,src72,src73,src74,src75,Bool.and_true]

def srows76 : List (List ℕ) := [[7,6,4,2,1,1,1,1,1,1,1],[7,6,4,2,2,1,1,1,1,1],[7,6,4,2,2,2,1,1,1],[7,6,4,2,2,2,2,1],[7,6,4,3,1,1,1,1,1,1],[7,6,4,3,2,1,1,1,1],[7,6,4,3,2,2,1,1],[7,6,4,3,2,2,2]]

theorem src76 : srows76.all sourceOK = true := by decide +kernel

def srows77 : List (List ℕ) := [[7,6,4,3,3,1,1,1],[7,6,4,3,3,2,1],[7,6,4,3,3,3],[7,6,4,4,1,1,1,1,1],[7,6,4,4,2,1,1,1],[7,6,4,4,2,2,1],[7,6,4,4,3,1,1],[7,6,4,4,3,2]]

theorem src77 : srows77.all sourceOK = true := by decide +kernel

def srows78 : List (List ℕ) := [[7,6,4,4,4,1],[7,6,5,1,1,1,1,1,1,1,1],[7,6,5,2,1,1,1,1,1,1],[7,6,5,2,2,1,1,1,1],[7,6,5,2,2,2,1,1],[7,6,5,2,2,2,2],[7,6,5,3,1,1,1,1,1],[7,6,5,3,2,1,1,1]]

theorem src78 : srows78.all sourceOK = true := by decide +kernel

def srows79 : List (List ℕ) := [[7,6,5,3,2,2,1],[7,6,5,3,3,1,1],[7,6,5,3,3,2],[7,6,5,4,1,1,1,1],[7,6,5,4,2,1,1],[7,6,5,4,2,2],[7,6,5,4,3,1],[7,6,5,4,4]]

theorem src79 : srows79.all sourceOK = true := by decide +kernel

def slab19 := srows76 ++ srows77 ++ srows78 ++ srows79

theorem slab_src19 : slab19.all sourceOK = true := by
  simp only [slab19,List.all_append,src76,src77,src78,src79,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
