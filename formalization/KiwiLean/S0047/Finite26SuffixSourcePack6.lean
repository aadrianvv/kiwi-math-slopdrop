import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows208 : List (List ℕ) := [[12,3,3,3,2,2,1],[12,3,3,3,3,1,1],[12,3,3,3,3,2],[12,4,1,1,1,1,1,1,1,1,1,1],[12,4,2,1,1,1,1,1,1,1,1],[12,4,2,2,1,1,1,1,1,1],[12,4,2,2,2,1,1,1,1],[12,4,2,2,2,2,1,1]]

theorem src208 : srows208.all sourceOK = true := by decide +kernel

def srows209 : List (List ℕ) := [[12,4,2,2,2,2,2],[12,4,3,1,1,1,1,1,1,1],[12,4,3,2,1,1,1,1,1],[12,4,3,2,2,1,1,1],[12,4,3,2,2,2,1],[12,4,3,3,1,1,1,1],[12,4,3,3,2,1,1],[12,4,3,3,2,2]]

theorem src209 : srows209.all sourceOK = true := by decide +kernel

def srows210 : List (List ℕ) := [[12,4,3,3,3,1],[12,4,4,1,1,1,1,1,1],[12,4,4,2,1,1,1,1],[12,4,4,2,2,1,1],[12,4,4,2,2,2],[12,4,4,3,1,1,1],[12,4,4,3,2,1],[12,4,4,3,3]]

theorem src210 : srows210.all sourceOK = true := by decide +kernel

def srows211 : List (List ℕ) := [[12,4,4,4,1,1],[12,4,4,4,2],[12,5,1,1,1,1,1,1,1,1,1],[12,5,2,1,1,1,1,1,1,1],[12,5,2,2,1,1,1,1,1],[12,5,2,2,2,1,1,1],[12,5,2,2,2,2,1],[12,5,3,1,1,1,1,1,1]]

theorem src211 : srows211.all sourceOK = true := by decide +kernel

def slab52 := srows208 ++ srows209 ++ srows210 ++ srows211

theorem slab_src52 : slab52.all sourceOK = true := by
  simp only [slab52,List.all_append,src208,src209,src210,src211,Bool.and_true]

def srows212 : List (List ℕ) := [[12,5,3,2,1,1,1,1],[12,5,3,2,2,1,1],[12,5,3,2,2,2],[12,5,3,3,1,1,1],[12,5,3,3,2,1],[12,5,3,3,3],[12,5,4,1,1,1,1,1],[12,5,4,2,1,1,1]]

theorem src212 : srows212.all sourceOK = true := by decide +kernel

def srows213 : List (List ℕ) := [[12,5,4,2,2,1],[12,5,4,3,1,1],[12,5,4,3,2],[12,5,4,4,1],[12,5,5,1,1,1,1],[12,5,5,2,1,1],[12,5,5,2,2],[12,5,5,3,1]]

theorem src213 : srows213.all sourceOK = true := by decide +kernel

def srows214 : List (List ℕ) := [[12,5,5,4],[12,6,1,1,1,1,1,1,1,1],[12,6,2,1,1,1,1,1,1],[12,6,2,2,1,1,1,1],[12,6,2,2,2,1,1],[12,6,2,2,2,2],[12,6,3,1,1,1,1,1],[12,6,3,2,1,1,1]]

theorem src214 : srows214.all sourceOK = true := by decide +kernel

def srows215 : List (List ℕ) := [[12,6,3,2,2,1],[12,6,3,3,1,1],[12,6,3,3,2],[12,6,4,1,1,1,1],[12,6,4,2,1,1],[12,6,4,2,2],[12,6,4,3,1],[12,6,4,4]]

theorem src215 : srows215.all sourceOK = true := by decide +kernel

def slab53 := srows212 ++ srows213 ++ srows214 ++ srows215

theorem slab_src53 : slab53.all sourceOK = true := by
  simp only [slab53,List.all_append,src212,src213,src214,src215,Bool.and_true]

def srows216 : List (List ℕ) := [[12,6,5,1,1,1],[12,6,5,2,1],[12,6,5,3],[12,6,6,1,1],[12,6,6,2],[12,7,1,1,1,1,1,1,1],[12,7,2,1,1,1,1,1],[12,7,2,2,1,1,1]]

theorem src216 : srows216.all sourceOK = true := by decide +kernel

def srows217 : List (List ℕ) := [[12,7,2,2,2,1],[12,7,3,1,1,1,1],[12,7,3,2,1,1],[12,7,3,2,2],[12,7,3,3,1],[12,7,4,1,1,1],[12,7,4,2,1],[12,7,4,3]]

theorem src217 : srows217.all sourceOK = true := by decide +kernel

def srows218 : List (List ℕ) := [[12,7,5,1,1],[12,7,5,2],[12,7,6,1],[12,7,7],[12,8,1,1,1,1,1,1],[12,8,2,1,1,1,1],[12,8,2,2,1,1],[12,8,2,2,2]]

theorem src218 : srows218.all sourceOK = true := by decide +kernel

def srows219 : List (List ℕ) := [[12,8,3,1,1,1],[12,8,3,2,1],[12,8,3,3],[12,8,4,1,1],[12,8,4,2],[12,8,5,1],[12,8,6],[12,9,1,1,1,1,1]]

theorem src219 : srows219.all sourceOK = true := by decide +kernel

def slab54 := srows216 ++ srows217 ++ srows218 ++ srows219

theorem slab_src54 : slab54.all sourceOK = true := by
  simp only [slab54,List.all_append,src216,src217,src218,src219,Bool.and_true]

def srows220 : List (List ℕ) := [[12,9,2,1,1,1],[12,9,2,2,1],[12,9,3,1,1],[12,9,3,2],[12,9,4,1],[12,9,5],[12,10,1,1,1,1],[12,10,2,1,1]]

theorem src220 : srows220.all sourceOK = true := by decide +kernel

def srows221 : List (List ℕ) := [[12,10,2,2],[12,10,3,1],[12,10,4],[12,11,1,1,1],[12,11,2,1],[12,11,3],[12,12,1,1],[12,12,2]]

theorem src221 : srows221.all sourceOK = true := by decide +kernel

def srows222 : List (List ℕ) := [[13,1,1,1,1,1,1,1,1,1,1,1,1,1],[13,2,1,1,1,1,1,1,1,1,1,1,1],[13,2,2,1,1,1,1,1,1,1,1,1],[13,2,2,2,1,1,1,1,1,1,1],[13,2,2,2,2,1,1,1,1,1],[13,2,2,2,2,2,1,1,1],[13,2,2,2,2,2,2,1],[13,3,1,1,1,1,1,1,1,1,1,1]]

theorem src222 : srows222.all sourceOK = true := by decide +kernel

def srows223 : List (List ℕ) := [[13,3,2,1,1,1,1,1,1,1,1],[13,3,2,2,1,1,1,1,1,1],[13,3,2,2,2,1,1,1,1],[13,3,2,2,2,2,1,1],[13,3,2,2,2,2,2],[13,3,3,1,1,1,1,1,1,1],[13,3,3,2,1,1,1,1,1],[13,3,3,2,2,1,1,1]]

theorem src223 : srows223.all sourceOK = true := by decide +kernel

def slab55 := srows220 ++ srows221 ++ srows222 ++ srows223

theorem slab_src55 : slab55.all sourceOK = true := by
  simp only [slab55,List.all_append,src220,src221,src222,src223,Bool.and_true]

def srows224 : List (List ℕ) := [[13,3,3,2,2,2,1],[13,3,3,3,1,1,1,1],[13,3,3,3,2,1,1],[13,3,3,3,2,2],[13,3,3,3,3,1],[13,4,1,1,1,1,1,1,1,1,1],[13,4,2,1,1,1,1,1,1,1],[13,4,2,2,1,1,1,1,1]]

theorem src224 : srows224.all sourceOK = true := by decide +kernel

def srows225 : List (List ℕ) := [[13,4,2,2,2,1,1,1],[13,4,2,2,2,2,1],[13,4,3,1,1,1,1,1,1],[13,4,3,2,1,1,1,1],[13,4,3,2,2,1,1],[13,4,3,2,2,2],[13,4,3,3,1,1,1],[13,4,3,3,2,1]]

theorem src225 : srows225.all sourceOK = true := by decide +kernel

def srows226 : List (List ℕ) := [[13,4,3,3,3],[13,4,4,1,1,1,1,1],[13,4,4,2,1,1,1],[13,4,4,2,2,1],[13,4,4,3,1,1],[13,4,4,3,2],[13,4,4,4,1],[13,5,1,1,1,1,1,1,1,1]]

theorem src226 : srows226.all sourceOK = true := by decide +kernel

def srows227 : List (List ℕ) := [[13,5,2,1,1,1,1,1,1],[13,5,2,2,1,1,1,1],[13,5,2,2,2,1,1],[13,5,2,2,2,2],[13,5,3,1,1,1,1,1],[13,5,3,2,1,1,1],[13,5,3,2,2,1],[13,5,3,3,1,1]]

theorem src227 : srows227.all sourceOK = true := by decide +kernel

def slab56 := srows224 ++ srows225 ++ srows226 ++ srows227

theorem slab_src56 : slab56.all sourceOK = true := by
  simp only [slab56,List.all_append,src224,src225,src226,src227,Bool.and_true]

def srows228 : List (List ℕ) := [[13,5,3,3,2],[13,5,4,1,1,1,1],[13,5,4,2,1,1],[13,5,4,2,2],[13,5,4,3,1],[13,5,4,4],[13,5,5,1,1,1],[13,5,5,2,1]]

theorem src228 : srows228.all sourceOK = true := by decide +kernel

def srows229 : List (List ℕ) := [[13,5,5,3],[13,6,1,1,1,1,1,1,1],[13,6,2,1,1,1,1,1],[13,6,2,2,1,1,1],[13,6,2,2,2,1],[13,6,3,1,1,1,1],[13,6,3,2,1,1],[13,6,3,2,2]]

theorem src229 : srows229.all sourceOK = true := by decide +kernel

def srows230 : List (List ℕ) := [[13,6,3,3,1],[13,6,4,1,1,1],[13,6,4,2,1],[13,6,4,3],[13,6,5,1,1],[13,6,5,2],[13,6,6,1],[13,7,1,1,1,1,1,1]]

theorem src230 : srows230.all sourceOK = true := by decide +kernel

def srows231 : List (List ℕ) := [[13,7,2,1,1,1,1],[13,7,2,2,1,1],[13,7,2,2,2],[13,7,3,1,1,1],[13,7,3,2,1],[13,7,3,3],[13,7,4,1,1],[13,7,4,2]]

theorem src231 : srows231.all sourceOK = true := by decide +kernel

def slab57 := srows228 ++ srows229 ++ srows230 ++ srows231

theorem slab_src57 : slab57.all sourceOK = true := by
  simp only [slab57,List.all_append,src228,src229,src230,src231,Bool.and_true]

def srows232 : List (List ℕ) := [[13,7,5,1],[13,7,6],[13,8,1,1,1,1,1],[13,8,2,1,1,1],[13,8,2,2,1],[13,8,3,1,1],[13,8,3,2],[13,8,4,1]]

theorem src232 : srows232.all sourceOK = true := by decide +kernel

def srows233 : List (List ℕ) := [[13,8,5],[13,9,1,1,1,1],[13,9,2,1,1],[13,9,2,2],[13,9,3,1],[13,9,4],[13,10,1,1,1],[13,10,2,1]]

theorem src233 : srows233.all sourceOK = true := by decide +kernel

def srows234 : List (List ℕ) := [[13,10,3],[13,11,1,1],[13,11,2],[13,12,1],[13,13],[14,1,1,1,1,1,1,1,1,1,1,1,1],[14,2,1,1,1,1,1,1,1,1,1,1],[14,2,2,1,1,1,1,1,1,1,1]]

theorem src234 : srows234.all sourceOK = true := by decide +kernel

def srows235 : List (List ℕ) := [[14,2,2,2,1,1,1,1,1,1],[14,2,2,2,2,1,1,1,1],[14,2,2,2,2,2,1,1],[14,2,2,2,2,2,2],[14,3,1,1,1,1,1,1,1,1,1],[14,3,2,1,1,1,1,1,1,1],[14,3,2,2,1,1,1,1,1],[14,3,2,2,2,1,1,1]]

theorem src235 : srows235.all sourceOK = true := by decide +kernel

def slab58 := srows232 ++ srows233 ++ srows234 ++ srows235

theorem slab_src58 : slab58.all sourceOK = true := by
  simp only [slab58,List.all_append,src232,src233,src234,src235,Bool.and_true]

def srows236 : List (List ℕ) := [[14,3,2,2,2,2,1],[14,3,3,1,1,1,1,1,1],[14,3,3,2,1,1,1,1],[14,3,3,2,2,1,1],[14,3,3,2,2,2],[14,3,3,3,1,1,1],[14,3,3,3,2,1],[14,3,3,3,3]]

theorem src236 : srows236.all sourceOK = true := by decide +kernel

def srows237 : List (List ℕ) := [[14,4,1,1,1,1,1,1,1,1],[14,4,2,1,1,1,1,1,1],[14,4,2,2,1,1,1,1],[14,4,2,2,2,1,1],[14,4,2,2,2,2],[14,4,3,1,1,1,1,1],[14,4,3,2,1,1,1],[14,4,3,2,2,1]]

theorem src237 : srows237.all sourceOK = true := by decide +kernel

def srows238 : List (List ℕ) := [[14,4,3,3,1,1],[14,4,3,3,2],[14,4,4,1,1,1,1],[14,4,4,2,1,1],[14,4,4,2,2],[14,4,4,3,1],[14,4,4,4],[14,5,1,1,1,1,1,1,1]]

theorem src238 : srows238.all sourceOK = true := by decide +kernel

def srows239 : List (List ℕ) := [[14,5,2,1,1,1,1,1],[14,5,2,2,1,1,1],[14,5,2,2,2,1],[14,5,3,1,1,1,1],[14,5,3,2,1,1],[14,5,3,2,2],[14,5,3,3,1],[14,5,4,1,1,1]]

theorem src239 : srows239.all sourceOK = true := by decide +kernel

def slab59 := srows236 ++ srows237 ++ srows238 ++ srows239

theorem slab_src59 : slab59.all sourceOK = true := by
  simp only [slab59,List.all_append,src236,src237,src238,src239,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
