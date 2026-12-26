import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows144 : List (List ℕ) := [[9,6,4,3,3,1],[9,6,4,4,1,1,1],[9,6,4,4,2,1],[9,6,4,4,3],[9,6,5,1,1,1,1,1,1],[9,6,5,2,1,1,1,1],[9,6,5,2,2,1,1],[9,6,5,2,2,2]]

theorem src144 : srows144.all sourceOK = true := by decide +kernel

def srows145 : List (List ℕ) := [[9,6,5,3,1,1,1],[9,6,5,3,2,1],[9,6,5,3,3],[9,6,5,4,1,1],[9,6,5,4,2],[9,6,5,5,1],[9,6,6,1,1,1,1,1],[9,6,6,2,1,1,1]]

theorem src145 : srows145.all sourceOK = true := by decide +kernel

def srows146 : List (List ℕ) := [[9,6,6,2,2,1],[9,6,6,3,1,1],[9,6,6,3,2],[9,6,6,4,1],[9,6,6,5],[9,7,1,1,1,1,1,1,1,1,1,1],[9,7,2,1,1,1,1,1,1,1,1],[9,7,2,2,1,1,1,1,1,1]]

theorem src146 : srows146.all sourceOK = true := by decide +kernel

def srows147 : List (List ℕ) := [[9,7,2,2,2,1,1,1,1],[9,7,2,2,2,2,1,1],[9,7,2,2,2,2,2],[9,7,3,1,1,1,1,1,1,1],[9,7,3,2,1,1,1,1,1],[9,7,3,2,2,1,1,1],[9,7,3,2,2,2,1],[9,7,3,3,1,1,1,1]]

theorem src147 : srows147.all sourceOK = true := by decide +kernel

def slab36 := srows144 ++ srows145 ++ srows146 ++ srows147

theorem slab_src36 : slab36.all sourceOK = true := by
  simp only [slab36,List.all_append,src144,src145,src146,src147,Bool.and_true]

def srows148 : List (List ℕ) := [[9,7,3,3,2,1,1],[9,7,3,3,2,2],[9,7,3,3,3,1],[9,7,4,1,1,1,1,1,1],[9,7,4,2,1,1,1,1],[9,7,4,2,2,1,1],[9,7,4,2,2,2],[9,7,4,3,1,1,1]]

theorem src148 : srows148.all sourceOK = true := by decide +kernel

def srows149 : List (List ℕ) := [[9,7,4,3,2,1],[9,7,4,3,3],[9,7,4,4,1,1],[9,7,4,4,2],[9,7,5,1,1,1,1,1],[9,7,5,2,1,1,1],[9,7,5,2,2,1],[9,7,5,3,1,1]]

theorem src149 : srows149.all sourceOK = true := by decide +kernel

def srows150 : List (List ℕ) := [[9,7,5,3,2],[9,7,5,4,1],[9,7,5,5],[9,7,6,1,1,1,1],[9,7,6,2,1,1],[9,7,6,2,2],[9,7,6,3,1],[9,7,6,4]]

theorem src150 : srows150.all sourceOK = true := by decide +kernel

def srows151 : List (List ℕ) := [[9,7,7,1,1,1],[9,7,7,2,1],[9,7,7,3],[9,8,1,1,1,1,1,1,1,1,1],[9,8,2,1,1,1,1,1,1,1],[9,8,2,2,1,1,1,1,1],[9,8,2,2,2,1,1,1],[9,8,2,2,2,2,1]]

theorem src151 : srows151.all sourceOK = true := by decide +kernel

def slab37 := srows148 ++ srows149 ++ srows150 ++ srows151

theorem slab_src37 : slab37.all sourceOK = true := by
  simp only [slab37,List.all_append,src148,src149,src150,src151,Bool.and_true]

def srows152 : List (List ℕ) := [[9,8,3,1,1,1,1,1,1],[9,8,3,2,1,1,1,1],[9,8,3,2,2,1,1],[9,8,3,2,2,2],[9,8,3,3,1,1,1],[9,8,3,3,2,1],[9,8,3,3,3],[9,8,4,1,1,1,1,1]]

theorem src152 : srows152.all sourceOK = true := by decide +kernel

def srows153 : List (List ℕ) := [[9,8,4,2,1,1,1],[9,8,4,2,2,1],[9,8,4,3,1,1],[9,8,4,3,2],[9,8,4,4,1],[9,8,5,1,1,1,1],[9,8,5,2,1,1],[9,8,5,2,2]]

theorem src153 : srows153.all sourceOK = true := by decide +kernel

def srows154 : List (List ℕ) := [[9,8,5,3,1],[9,8,5,4],[9,8,6,1,1,1],[9,8,6,2,1],[9,8,6,3],[9,8,7,1,1],[9,8,7,2],[9,8,8,1]]

theorem src154 : srows154.all sourceOK = true := by decide +kernel

def srows155 : List (List ℕ) := [[9,9,1,1,1,1,1,1,1,1],[9,9,2,1,1,1,1,1,1],[9,9,2,2,1,1,1,1],[9,9,2,2,2,1,1],[9,9,2,2,2,2],[9,9,3,1,1,1,1,1],[9,9,3,2,1,1,1],[9,9,3,2,2,1]]

theorem src155 : srows155.all sourceOK = true := by decide +kernel

def slab38 := srows152 ++ srows153 ++ srows154 ++ srows155

theorem slab_src38 : slab38.all sourceOK = true := by
  simp only [slab38,List.all_append,src152,src153,src154,src155,Bool.and_true]

def srows156 : List (List ℕ) := [[9,9,3,3,1,1],[9,9,3,3,2],[9,9,4,1,1,1,1],[9,9,4,2,1,1],[9,9,4,2,2],[9,9,4,3,1],[9,9,4,4],[9,9,5,1,1,1]]

theorem src156 : srows156.all sourceOK = true := by decide +kernel

def srows157 : List (List ℕ) := [[9,9,5,2,1],[9,9,5,3],[9,9,6,1,1],[9,9,6,2],[9,9,7,1],[9,9,8],[10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src157 : srows157.all sourceOK = true := by decide +kernel

def srows158 : List (List ℕ) := [[10,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[10,2,2,2,1,1,1,1,1,1,1,1,1,1],[10,2,2,2,2,1,1,1,1,1,1,1,1],[10,2,2,2,2,2,1,1,1,1,1,1],[10,2,2,2,2,2,2,1,1,1,1],[10,2,2,2,2,2,2,2,1,1],[10,2,2,2,2,2,2,2,2],[10,3,1,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src158 : srows158.all sourceOK = true := by decide +kernel

def srows159 : List (List ℕ) := [[10,3,2,1,1,1,1,1,1,1,1,1,1,1],[10,3,2,2,1,1,1,1,1,1,1,1,1],[10,3,2,2,2,1,1,1,1,1,1,1],[10,3,2,2,2,2,1,1,1,1,1],[10,3,2,2,2,2,2,1,1,1],[10,3,2,2,2,2,2,2,1],[10,3,3,1,1,1,1,1,1,1,1,1,1],[10,3,3,2,1,1,1,1,1,1,1,1]]

theorem src159 : srows159.all sourceOK = true := by decide +kernel

def slab39 := srows156 ++ srows157 ++ srows158 ++ srows159

theorem slab_src39 : slab39.all sourceOK = true := by
  simp only [slab39,List.all_append,src156,src157,src158,src159,Bool.and_true]

def srows160 : List (List ℕ) := [[10,3,3,2,2,1,1,1,1,1,1],[10,3,3,2,2,2,1,1,1,1],[10,3,3,2,2,2,2,1,1],[10,3,3,2,2,2,2,2],[10,3,3,3,1,1,1,1,1,1,1],[10,3,3,3,2,1,1,1,1,1],[10,3,3,3,2,2,1,1,1],[10,3,3,3,2,2,2,1]]

theorem src160 : srows160.all sourceOK = true := by decide +kernel

def srows161 : List (List ℕ) := [[10,3,3,3,3,1,1,1,1],[10,3,3,3,3,2,1,1],[10,3,3,3,3,2,2],[10,3,3,3,3,3,1],[10,4,1,1,1,1,1,1,1,1,1,1,1,1],[10,4,2,1,1,1,1,1,1,1,1,1,1],[10,4,2,2,1,1,1,1,1,1,1,1],[10,4,2,2,2,1,1,1,1,1,1]]

theorem src161 : srows161.all sourceOK = true := by decide +kernel

def srows162 : List (List ℕ) := [[10,4,2,2,2,2,1,1,1,1],[10,4,2,2,2,2,2,1,1],[10,4,2,2,2,2,2,2],[10,4,3,1,1,1,1,1,1,1,1,1],[10,4,3,2,1,1,1,1,1,1,1],[10,4,3,2,2,1,1,1,1,1],[10,4,3,2,2,2,1,1,1],[10,4,3,2,2,2,2,1]]

theorem src162 : srows162.all sourceOK = true := by decide +kernel

def srows163 : List (List ℕ) := [[10,4,3,3,1,1,1,1,1,1],[10,4,3,3,2,1,1,1,1],[10,4,3,3,2,2,1,1],[10,4,3,3,2,2,2],[10,4,3,3,3,1,1,1],[10,4,3,3,3,2,1],[10,4,3,3,3,3],[10,4,4,1,1,1,1,1,1,1,1]]

theorem src163 : srows163.all sourceOK = true := by decide +kernel

def slab40 := srows160 ++ srows161 ++ srows162 ++ srows163

theorem slab_src40 : slab40.all sourceOK = true := by
  simp only [slab40,List.all_append,src160,src161,src162,src163,Bool.and_true]

def srows164 : List (List ℕ) := [[10,4,4,2,1,1,1,1,1,1],[10,4,4,2,2,1,1,1,1],[10,4,4,2,2,2,1,1],[10,4,4,2,2,2,2],[10,4,4,3,1,1,1,1,1],[10,4,4,3,2,1,1,1],[10,4,4,3,2,2,1],[10,4,4,3,3,1,1]]

theorem src164 : srows164.all sourceOK = true := by decide +kernel

def srows165 : List (List ℕ) := [[10,4,4,3,3,2],[10,4,4,4,1,1,1,1],[10,4,4,4,2,1,1],[10,4,4,4,2,2],[10,4,4,4,3,1],[10,4,4,4,4],[10,5,1,1,1,1,1,1,1,1,1,1,1],[10,5,2,1,1,1,1,1,1,1,1,1]]

theorem src165 : srows165.all sourceOK = true := by decide +kernel

def srows166 : List (List ℕ) := [[10,5,2,2,1,1,1,1,1,1,1],[10,5,2,2,2,1,1,1,1,1],[10,5,2,2,2,2,1,1,1],[10,5,2,2,2,2,2,1],[10,5,3,1,1,1,1,1,1,1,1],[10,5,3,2,1,1,1,1,1,1],[10,5,3,2,2,1,1,1,1],[10,5,3,2,2,2,1,1]]

theorem src166 : srows166.all sourceOK = true := by decide +kernel

def srows167 : List (List ℕ) := [[10,5,3,2,2,2,2],[10,5,3,3,1,1,1,1,1],[10,5,3,3,2,1,1,1],[10,5,3,3,2,2,1],[10,5,3,3,3,1,1],[10,5,3,3,3,2],[10,5,4,1,1,1,1,1,1,1],[10,5,4,2,1,1,1,1,1]]

theorem src167 : srows167.all sourceOK = true := by decide +kernel

def slab41 := srows164 ++ srows165 ++ srows166 ++ srows167

theorem slab_src41 : slab41.all sourceOK = true := by
  simp only [slab41,List.all_append,src164,src165,src166,src167,Bool.and_true]

def srows168 : List (List ℕ) := [[10,5,4,2,2,1,1,1],[10,5,4,2,2,2,1],[10,5,4,3,1,1,1,1],[10,5,4,3,2,1,1],[10,5,4,3,2,2],[10,5,4,3,3,1],[10,5,4,4,1,1,1],[10,5,4,4,2,1]]

theorem src168 : srows168.all sourceOK = true := by decide +kernel

def srows169 : List (List ℕ) := [[10,5,4,4,3],[10,5,5,1,1,1,1,1,1],[10,5,5,2,1,1,1,1],[10,5,5,2,2,1,1],[10,5,5,2,2,2],[10,5,5,3,1,1,1],[10,5,5,3,2,1],[10,5,5,3,3]]

theorem src169 : srows169.all sourceOK = true := by decide +kernel

def srows170 : List (List ℕ) := [[10,5,5,4,1,1],[10,5,5,4,2],[10,5,5,5,1],[10,6,1,1,1,1,1,1,1,1,1,1],[10,6,2,1,1,1,1,1,1,1,1],[10,6,2,2,1,1,1,1,1,1],[10,6,2,2,2,1,1,1,1],[10,6,2,2,2,2,1,1]]

theorem src170 : srows170.all sourceOK = true := by decide +kernel

def srows171 : List (List ℕ) := [[10,6,2,2,2,2,2],[10,6,3,1,1,1,1,1,1,1],[10,6,3,2,1,1,1,1,1],[10,6,3,2,2,1,1,1],[10,6,3,2,2,2,1],[10,6,3,3,1,1,1,1],[10,6,3,3,2,1,1],[10,6,3,3,2,2]]

theorem src171 : srows171.all sourceOK = true := by decide +kernel

def slab42 := srows168 ++ srows169 ++ srows170 ++ srows171

theorem slab_src42 : slab42.all sourceOK = true := by
  simp only [slab42,List.all_append,src168,src169,src170,src171,Bool.and_true]

def srows172 : List (List ℕ) := [[10,6,3,3,3,1],[10,6,4,1,1,1,1,1,1],[10,6,4,2,1,1,1,1],[10,6,4,2,2,1,1],[10,6,4,2,2,2],[10,6,4,3,1,1,1],[10,6,4,3,2,1],[10,6,4,3,3]]

theorem src172 : srows172.all sourceOK = true := by decide +kernel

def srows173 : List (List ℕ) := [[10,6,4,4,1,1],[10,6,4,4,2],[10,6,5,1,1,1,1,1],[10,6,5,2,1,1,1],[10,6,5,2,2,1],[10,6,5,3,1,1],[10,6,5,3,2],[10,6,5,4,1]]

theorem src173 : srows173.all sourceOK = true := by decide +kernel

def srows174 : List (List ℕ) := [[10,6,5,5],[10,6,6,1,1,1,1],[10,6,6,2,1,1],[10,6,6,2,2],[10,6,6,3,1],[10,6,6,4],[10,7,1,1,1,1,1,1,1,1,1],[10,7,2,1,1,1,1,1,1,1]]

theorem src174 : srows174.all sourceOK = true := by decide +kernel

def srows175 : List (List ℕ) := [[10,7,2,2,1,1,1,1,1],[10,7,2,2,2,1,1,1],[10,7,2,2,2,2,1],[10,7,3,1,1,1,1,1,1],[10,7,3,2,1,1,1,1],[10,7,3,2,2,1,1],[10,7,3,2,2,2],[10,7,3,3,1,1,1]]

theorem src175 : srows175.all sourceOK = true := by decide +kernel

def slab43 := srows172 ++ srows173 ++ srows174 ++ srows175

theorem slab_src43 : slab43.all sourceOK = true := by
  simp only [slab43,List.all_append,src172,src173,src174,src175,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
