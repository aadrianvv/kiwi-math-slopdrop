import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows112 : List (List ℕ) := [[8,6,4,4,4],[8,6,5,1,1,1,1,1,1,1],[8,6,5,2,1,1,1,1,1],[8,6,5,2,2,1,1,1],[8,6,5,2,2,2,1],[8,6,5,3,1,1,1,1],[8,6,5,3,2,1,1],[8,6,5,3,2,2]]

theorem src112 : srows112.all sourceOK = true := by decide +kernel

def srows113 : List (List ℕ) := [[8,6,5,3,3,1],[8,6,5,4,1,1,1],[8,6,5,4,2,1],[8,6,5,4,3],[8,6,5,5,1,1],[8,6,5,5,2],[8,6,6,1,1,1,1,1,1],[8,6,6,2,1,1,1,1]]

theorem src113 : srows113.all sourceOK = true := by decide +kernel

def srows114 : List (List ℕ) := [[8,6,6,2,2,1,1],[8,6,6,2,2,2],[8,6,6,3,1,1,1],[8,6,6,3,2,1],[8,6,6,3,3],[8,6,6,4,1,1],[8,6,6,4,2],[8,6,6,5,1]]

theorem src114 : srows114.all sourceOK = true := by decide +kernel

def srows115 : List (List ℕ) := [[8,6,6,6],[8,7,1,1,1,1,1,1,1,1,1,1,1],[8,7,2,1,1,1,1,1,1,1,1,1],[8,7,2,2,1,1,1,1,1,1,1],[8,7,2,2,2,1,1,1,1,1],[8,7,2,2,2,2,1,1,1],[8,7,2,2,2,2,2,1],[8,7,3,1,1,1,1,1,1,1,1]]

theorem src115 : srows115.all sourceOK = true := by decide +kernel

def slab28 := srows112 ++ srows113 ++ srows114 ++ srows115

theorem slab_src28 : slab28.all sourceOK = true := by
  simp only [slab28,List.all_append,src112,src113,src114,src115,Bool.and_true]

def srows116 : List (List ℕ) := [[8,7,3,2,1,1,1,1,1,1],[8,7,3,2,2,1,1,1,1],[8,7,3,2,2,2,1,1],[8,7,3,2,2,2,2],[8,7,3,3,1,1,1,1,1],[8,7,3,3,2,1,1,1],[8,7,3,3,2,2,1],[8,7,3,3,3,1,1]]

theorem src116 : srows116.all sourceOK = true := by decide +kernel

def srows117 : List (List ℕ) := [[8,7,3,3,3,2],[8,7,4,1,1,1,1,1,1,1],[8,7,4,2,1,1,1,1,1],[8,7,4,2,2,1,1,1],[8,7,4,2,2,2,1],[8,7,4,3,1,1,1,1],[8,7,4,3,2,1,1],[8,7,4,3,2,2]]

theorem src117 : srows117.all sourceOK = true := by decide +kernel

def srows118 : List (List ℕ) := [[8,7,4,3,3,1],[8,7,4,4,1,1,1],[8,7,4,4,2,1],[8,7,4,4,3],[8,7,5,1,1,1,1,1,1],[8,7,5,2,1,1,1,1],[8,7,5,2,2,1,1],[8,7,5,2,2,2]]

theorem src118 : srows118.all sourceOK = true := by decide +kernel

def srows119 : List (List ℕ) := [[8,7,5,3,1,1,1],[8,7,5,3,2,1],[8,7,5,3,3],[8,7,5,4,1,1],[8,7,5,4,2],[8,7,5,5,1],[8,7,6,1,1,1,1,1],[8,7,6,2,1,1,1]]

theorem src119 : srows119.all sourceOK = true := by decide +kernel

def slab29 := srows116 ++ srows117 ++ srows118 ++ srows119

theorem slab_src29 : slab29.all sourceOK = true := by
  simp only [slab29,List.all_append,src116,src117,src118,src119,Bool.and_true]

def srows120 : List (List ℕ) := [[8,7,6,2,2,1],[8,7,6,3,1,1],[8,7,6,3,2],[8,7,6,4,1],[8,7,6,5],[8,7,7,1,1,1,1],[8,7,7,2,1,1],[8,7,7,2,2]]

theorem src120 : srows120.all sourceOK = true := by decide +kernel

def srows121 : List (List ℕ) := [[8,7,7,3,1],[8,7,7,4],[8,8,1,1,1,1,1,1,1,1,1,1],[8,8,2,1,1,1,1,1,1,1,1],[8,8,2,2,1,1,1,1,1,1],[8,8,2,2,2,1,1,1,1],[8,8,2,2,2,2,1,1],[8,8,2,2,2,2,2]]

theorem src121 : srows121.all sourceOK = true := by decide +kernel

def srows122 : List (List ℕ) := [[8,8,3,1,1,1,1,1,1,1],[8,8,3,2,1,1,1,1,1],[8,8,3,2,2,1,1,1],[8,8,3,2,2,2,1],[8,8,3,3,1,1,1,1],[8,8,3,3,2,1,1],[8,8,3,3,2,2],[8,8,3,3,3,1]]

theorem src122 : srows122.all sourceOK = true := by decide +kernel

def srows123 : List (List ℕ) := [[8,8,4,1,1,1,1,1,1],[8,8,4,2,1,1,1,1],[8,8,4,2,2,1,1],[8,8,4,2,2,2],[8,8,4,3,1,1,1],[8,8,4,3,2,1],[8,8,4,3,3],[8,8,4,4,1,1]]

theorem src123 : srows123.all sourceOK = true := by decide +kernel

def slab30 := srows120 ++ srows121 ++ srows122 ++ srows123

theorem slab_src30 : slab30.all sourceOK = true := by
  simp only [slab30,List.all_append,src120,src121,src122,src123,Bool.and_true]

def srows124 : List (List ℕ) := [[8,8,4,4,2],[8,8,5,1,1,1,1,1],[8,8,5,2,1,1,1],[8,8,5,2,2,1],[8,8,5,3,1,1],[8,8,5,3,2],[8,8,5,4,1],[8,8,5,5]]

theorem src124 : srows124.all sourceOK = true := by decide +kernel

def srows125 : List (List ℕ) := [[8,8,6,1,1,1,1],[8,8,6,2,1,1],[8,8,6,2,2],[8,8,6,3,1],[8,8,6,4],[8,8,7,1,1,1],[8,8,7,2,1],[8,8,7,3]]

theorem src125 : srows125.all sourceOK = true := by decide +kernel

def srows126 : List (List ℕ) := [[8,8,8,1,1],[8,8,8,2],[9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[9,2,2,2,2,1,1,1,1,1,1,1,1,1],[9,2,2,2,2,2,1,1,1,1,1,1,1]]

theorem src126 : srows126.all sourceOK = true := by decide +kernel

def srows127 : List (List ℕ) := [[9,2,2,2,2,2,2,1,1,1,1,1],[9,2,2,2,2,2,2,2,1,1,1],[9,2,2,2,2,2,2,2,2,1],[9,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[9,3,2,2,1,1,1,1,1,1,1,1,1,1],[9,3,2,2,2,1,1,1,1,1,1,1,1],[9,3,2,2,2,2,1,1,1,1,1,1]]

theorem src127 : srows127.all sourceOK = true := by decide +kernel

def slab31 := srows124 ++ srows125 ++ srows126 ++ srows127

theorem slab_src31 : slab31.all sourceOK = true := by
  simp only [slab31,List.all_append,src124,src125,src126,src127,Bool.and_true]

def srows128 : List (List ℕ) := [[9,3,2,2,2,2,2,1,1,1,1],[9,3,2,2,2,2,2,2,1,1],[9,3,2,2,2,2,2,2,2],[9,3,3,1,1,1,1,1,1,1,1,1,1,1],[9,3,3,2,1,1,1,1,1,1,1,1,1],[9,3,3,2,2,1,1,1,1,1,1,1],[9,3,3,2,2,2,1,1,1,1,1],[9,3,3,2,2,2,2,1,1,1]]

theorem src128 : srows128.all sourceOK = true := by decide +kernel

def srows129 : List (List ℕ) := [[9,3,3,2,2,2,2,2,1],[9,3,3,3,1,1,1,1,1,1,1,1],[9,3,3,3,2,1,1,1,1,1,1],[9,3,3,3,2,2,1,1,1,1],[9,3,3,3,2,2,2,1,1],[9,3,3,3,2,2,2,2],[9,3,3,3,3,1,1,1,1,1],[9,3,3,3,3,2,1,1,1]]

theorem src129 : srows129.all sourceOK = true := by decide +kernel

def srows130 : List (List ℕ) := [[9,3,3,3,3,2,2,1],[9,3,3,3,3,3,1,1],[9,3,3,3,3,3,2],[9,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[9,4,2,1,1,1,1,1,1,1,1,1,1,1],[9,4,2,2,1,1,1,1,1,1,1,1,1],[9,4,2,2,2,1,1,1,1,1,1,1],[9,4,2,2,2,2,1,1,1,1,1]]

theorem src130 : srows130.all sourceOK = true := by decide +kernel

def srows131 : List (List ℕ) := [[9,4,2,2,2,2,2,1,1,1],[9,4,2,2,2,2,2,2,1],[9,4,3,1,1,1,1,1,1,1,1,1,1],[9,4,3,2,1,1,1,1,1,1,1,1],[9,4,3,2,2,1,1,1,1,1,1],[9,4,3,2,2,2,1,1,1,1],[9,4,3,2,2,2,2,1,1],[9,4,3,2,2,2,2,2]]

theorem src131 : srows131.all sourceOK = true := by decide +kernel

def slab32 := srows128 ++ srows129 ++ srows130 ++ srows131

theorem slab_src32 : slab32.all sourceOK = true := by
  simp only [slab32,List.all_append,src128,src129,src130,src131,Bool.and_true]

def srows132 : List (List ℕ) := [[9,4,3,3,1,1,1,1,1,1,1],[9,4,3,3,2,1,1,1,1,1],[9,4,3,3,2,2,1,1,1],[9,4,3,3,2,2,2,1],[9,4,3,3,3,1,1,1,1],[9,4,3,3,3,2,1,1],[9,4,3,3,3,2,2],[9,4,3,3,3,3,1]]

theorem src132 : srows132.all sourceOK = true := by decide +kernel

def srows133 : List (List ℕ) := [[9,4,4,1,1,1,1,1,1,1,1,1],[9,4,4,2,1,1,1,1,1,1,1],[9,4,4,2,2,1,1,1,1,1],[9,4,4,2,2,2,1,1,1],[9,4,4,2,2,2,2,1],[9,4,4,3,1,1,1,1,1,1],[9,4,4,3,2,1,1,1,1],[9,4,4,3,2,2,1,1]]

theorem src133 : srows133.all sourceOK = true := by decide +kernel

def srows134 : List (List ℕ) := [[9,4,4,3,2,2,2],[9,4,4,3,3,1,1,1],[9,4,4,3,3,2,1],[9,4,4,3,3,3],[9,4,4,4,1,1,1,1,1],[9,4,4,4,2,1,1,1],[9,4,4,4,2,2,1],[9,4,4,4,3,1,1]]

theorem src134 : srows134.all sourceOK = true := by decide +kernel

def srows135 : List (List ℕ) := [[9,4,4,4,3,2],[9,4,4,4,4,1],[9,5,1,1,1,1,1,1,1,1,1,1,1,1],[9,5,2,1,1,1,1,1,1,1,1,1,1],[9,5,2,2,1,1,1,1,1,1,1,1],[9,5,2,2,2,1,1,1,1,1,1],[9,5,2,2,2,2,1,1,1,1],[9,5,2,2,2,2,2,1,1]]

theorem src135 : srows135.all sourceOK = true := by decide +kernel

def slab33 := srows132 ++ srows133 ++ srows134 ++ srows135

theorem slab_src33 : slab33.all sourceOK = true := by
  simp only [slab33,List.all_append,src132,src133,src134,src135,Bool.and_true]

def srows136 : List (List ℕ) := [[9,5,2,2,2,2,2,2],[9,5,3,1,1,1,1,1,1,1,1,1],[9,5,3,2,1,1,1,1,1,1,1],[9,5,3,2,2,1,1,1,1,1],[9,5,3,2,2,2,1,1,1],[9,5,3,2,2,2,2,1],[9,5,3,3,1,1,1,1,1,1],[9,5,3,3,2,1,1,1,1]]

theorem src136 : srows136.all sourceOK = true := by decide +kernel

def srows137 : List (List ℕ) := [[9,5,3,3,2,2,1,1],[9,5,3,3,2,2,2],[9,5,3,3,3,1,1,1],[9,5,3,3,3,2,1],[9,5,3,3,3,3],[9,5,4,1,1,1,1,1,1,1,1],[9,5,4,2,1,1,1,1,1,1],[9,5,4,2,2,1,1,1,1]]

theorem src137 : srows137.all sourceOK = true := by decide +kernel

def srows138 : List (List ℕ) := [[9,5,4,2,2,2,1,1],[9,5,4,2,2,2,2],[9,5,4,3,1,1,1,1,1],[9,5,4,3,2,1,1,1],[9,5,4,3,2,2,1],[9,5,4,3,3,1,1],[9,5,4,3,3,2],[9,5,4,4,1,1,1,1]]

theorem src138 : srows138.all sourceOK = true := by decide +kernel

def srows139 : List (List ℕ) := [[9,5,4,4,2,1,1],[9,5,4,4,2,2],[9,5,4,4,3,1],[9,5,4,4,4],[9,5,5,1,1,1,1,1,1,1],[9,5,5,2,1,1,1,1,1],[9,5,5,2,2,1,1,1],[9,5,5,2,2,2,1]]

theorem src139 : srows139.all sourceOK = true := by decide +kernel

def slab34 := srows136 ++ srows137 ++ srows138 ++ srows139

theorem slab_src34 : slab34.all sourceOK = true := by
  simp only [slab34,List.all_append,src136,src137,src138,src139,Bool.and_true]

def srows140 : List (List ℕ) := [[9,5,5,3,1,1,1,1],[9,5,5,3,2,1,1],[9,5,5,3,2,2],[9,5,5,3,3,1],[9,5,5,4,1,1,1],[9,5,5,4,2,1],[9,5,5,4,3],[9,5,5,5,1,1]]

theorem src140 : srows140.all sourceOK = true := by decide +kernel

def srows141 : List (List ℕ) := [[9,5,5,5,2],[9,6,1,1,1,1,1,1,1,1,1,1,1],[9,6,2,1,1,1,1,1,1,1,1,1],[9,6,2,2,1,1,1,1,1,1,1],[9,6,2,2,2,1,1,1,1,1],[9,6,2,2,2,2,1,1,1],[9,6,2,2,2,2,2,1],[9,6,3,1,1,1,1,1,1,1,1]]

theorem src141 : srows141.all sourceOK = true := by decide +kernel

def srows142 : List (List ℕ) := [[9,6,3,2,1,1,1,1,1,1],[9,6,3,2,2,1,1,1,1],[9,6,3,2,2,2,1,1],[9,6,3,2,2,2,2],[9,6,3,3,1,1,1,1,1],[9,6,3,3,2,1,1,1],[9,6,3,3,2,2,1],[9,6,3,3,3,1,1]]

theorem src142 : srows142.all sourceOK = true := by decide +kernel

def srows143 : List (List ℕ) := [[9,6,3,3,3,2],[9,6,4,1,1,1,1,1,1,1],[9,6,4,2,1,1,1,1,1],[9,6,4,2,2,1,1,1],[9,6,4,2,2,2,1],[9,6,4,3,1,1,1,1],[9,6,4,3,2,1,1],[9,6,4,3,2,2]]

theorem src143 : srows143.all sourceOK = true := by decide +kernel

def slab35 := srows140 ++ srows141 ++ srows142 ++ srows143

theorem slab_src35 : slab35.all sourceOK = true := by
  simp only [slab35,List.all_append,src140,src141,src142,src143,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
