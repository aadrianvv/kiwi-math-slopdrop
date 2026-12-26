import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows80 : List (List ℕ) := [[7,6,5,5,1,1,1],[7,6,5,5,2,1],[7,6,5,5,3],[7,6,6,1,1,1,1,1,1,1],[7,6,6,2,1,1,1,1,1],[7,6,6,2,2,1,1,1],[7,6,6,2,2,2,1],[7,6,6,3,1,1,1,1]]

theorem src80 : srows80.all sourceOK = true := by decide +kernel

def srows81 : List (List ℕ) := [[7,6,6,3,2,1,1],[7,6,6,3,2,2],[7,6,6,3,3,1],[7,6,6,4,1,1,1],[7,6,6,4,2,1],[7,6,6,4,3],[7,6,6,5,1,1],[7,6,6,5,2]]

theorem src81 : srows81.all sourceOK = true := by decide +kernel

def srows82 : List (List ℕ) := [[7,6,6,6,1],[7,7,1,1,1,1,1,1,1,1,1,1,1,1],[7,7,2,1,1,1,1,1,1,1,1,1,1],[7,7,2,2,1,1,1,1,1,1,1,1],[7,7,2,2,2,1,1,1,1,1,1],[7,7,2,2,2,2,1,1,1,1],[7,7,2,2,2,2,2,1,1],[7,7,2,2,2,2,2,2]]

theorem src82 : srows82.all sourceOK = true := by decide +kernel

def srows83 : List (List ℕ) := [[7,7,3,1,1,1,1,1,1,1,1,1],[7,7,3,2,1,1,1,1,1,1,1],[7,7,3,2,2,1,1,1,1,1],[7,7,3,2,2,2,1,1,1],[7,7,3,2,2,2,2,1],[7,7,3,3,1,1,1,1,1,1],[7,7,3,3,2,1,1,1,1],[7,7,3,3,2,2,1,1]]

theorem src83 : srows83.all sourceOK = true := by decide +kernel

def slab20 := srows80 ++ srows81 ++ srows82 ++ srows83

theorem slab_src20 : slab20.all sourceOK = true := by
  simp only [slab20,List.all_append,src80,src81,src82,src83,Bool.and_true]

def srows84 : List (List ℕ) := [[7,7,3,3,2,2,2],[7,7,3,3,3,1,1,1],[7,7,3,3,3,2,1],[7,7,3,3,3,3],[7,7,4,1,1,1,1,1,1,1,1],[7,7,4,2,1,1,1,1,1,1],[7,7,4,2,2,1,1,1,1],[7,7,4,2,2,2,1,1]]

theorem src84 : srows84.all sourceOK = true := by decide +kernel

def srows85 : List (List ℕ) := [[7,7,4,2,2,2,2],[7,7,4,3,1,1,1,1,1],[7,7,4,3,2,1,1,1],[7,7,4,3,2,2,1],[7,7,4,3,3,1,1],[7,7,4,3,3,2],[7,7,4,4,1,1,1,1],[7,7,4,4,2,1,1]]

theorem src85 : srows85.all sourceOK = true := by decide +kernel

def srows86 : List (List ℕ) := [[7,7,4,4,2,2],[7,7,4,4,3,1],[7,7,4,4,4],[7,7,5,1,1,1,1,1,1,1],[7,7,5,2,1,1,1,1,1],[7,7,5,2,2,1,1,1],[7,7,5,2,2,2,1],[7,7,5,3,1,1,1,1]]

theorem src86 : srows86.all sourceOK = true := by decide +kernel

def srows87 : List (List ℕ) := [[7,7,5,3,2,1,1],[7,7,5,3,2,2],[7,7,5,3,3,1],[7,7,5,4,1,1,1],[7,7,5,4,2,1],[7,7,5,4,3],[7,7,5,5,1,1],[7,7,5,5,2]]

theorem src87 : srows87.all sourceOK = true := by decide +kernel

def slab21 := srows84 ++ srows85 ++ srows86 ++ srows87

theorem slab_src21 : slab21.all sourceOK = true := by
  simp only [slab21,List.all_append,src84,src85,src86,src87,Bool.and_true]

def srows88 : List (List ℕ) := [[7,7,6,1,1,1,1,1,1],[7,7,6,2,1,1,1,1],[7,7,6,2,2,1,1],[7,7,6,2,2,2],[7,7,6,3,1,1,1],[7,7,6,3,2,1],[7,7,6,3,3],[7,7,6,4,1,1]]

theorem src88 : srows88.all sourceOK = true := by decide +kernel

def srows89 : List (List ℕ) := [[7,7,6,4,2],[7,7,6,5,1],[7,7,6,6],[7,7,7,1,1,1,1,1],[7,7,7,2,1,1,1],[7,7,7,2,2,1],[7,7,7,3,1,1],[7,7,7,3,2]]

theorem src89 : srows89.all sourceOK = true := by decide +kernel

def srows90 : List (List ℕ) := [[7,7,7,4,1],[7,7,7,5],[8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[8,2,2,2,2,2,1,1,1,1,1,1,1,1]]

theorem src90 : srows90.all sourceOK = true := by decide +kernel

def srows91 : List (List ℕ) := [[8,2,2,2,2,2,2,1,1,1,1,1,1],[8,2,2,2,2,2,2,2,1,1,1,1],[8,2,2,2,2,2,2,2,2,1,1],[8,2,2,2,2,2,2,2,2,2],[8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[8,3,2,2,2,1,1,1,1,1,1,1,1,1]]

theorem src91 : srows91.all sourceOK = true := by decide +kernel

def slab22 := srows88 ++ srows89 ++ srows90 ++ srows91

theorem slab_src22 : slab22.all sourceOK = true := by
  simp only [slab22,List.all_append,src88,src89,src90,src91,Bool.and_true]

def srows92 : List (List ℕ) := [[8,3,2,2,2,2,1,1,1,1,1,1,1],[8,3,2,2,2,2,2,1,1,1,1,1],[8,3,2,2,2,2,2,2,1,1,1],[8,3,2,2,2,2,2,2,2,1],[8,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,1,1,1,1,1,1,1,1,1,1],[8,3,3,2,2,1,1,1,1,1,1,1,1],[8,3,3,2,2,2,1,1,1,1,1,1]]

theorem src92 : srows92.all sourceOK = true := by decide +kernel

def srows93 : List (List ℕ) := [[8,3,3,2,2,2,2,1,1,1,1],[8,3,3,2,2,2,2,2,1,1],[8,3,3,2,2,2,2,2,2],[8,3,3,3,1,1,1,1,1,1,1,1,1],[8,3,3,3,2,1,1,1,1,1,1,1],[8,3,3,3,2,2,1,1,1,1,1],[8,3,3,3,2,2,2,1,1,1],[8,3,3,3,2,2,2,2,1]]

theorem src93 : srows93.all sourceOK = true := by decide +kernel

def srows94 : List (List ℕ) := [[8,3,3,3,3,1,1,1,1,1,1],[8,3,3,3,3,2,1,1,1,1],[8,3,3,3,3,2,2,1,1],[8,3,3,3,3,2,2,2],[8,3,3,3,3,3,1,1,1],[8,3,3,3,3,3,2,1],[8,3,3,3,3,3,3],[8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src94 : srows94.all sourceOK = true := by decide +kernel

def srows95 : List (List ℕ) := [[8,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,1,1,1,1,1,1,1,1,1,1],[8,4,2,2,2,1,1,1,1,1,1,1,1],[8,4,2,2,2,2,1,1,1,1,1,1],[8,4,2,2,2,2,2,1,1,1,1],[8,4,2,2,2,2,2,2,1,1],[8,4,2,2,2,2,2,2,2],[8,4,3,1,1,1,1,1,1,1,1,1,1,1]]

theorem src95 : srows95.all sourceOK = true := by decide +kernel

def slab23 := srows92 ++ srows93 ++ srows94 ++ srows95

theorem slab_src23 : slab23.all sourceOK = true := by
  simp only [slab23,List.all_append,src92,src93,src94,src95,Bool.and_true]

def srows96 : List (List ℕ) := [[8,4,3,2,1,1,1,1,1,1,1,1,1],[8,4,3,2,2,1,1,1,1,1,1,1],[8,4,3,2,2,2,1,1,1,1,1],[8,4,3,2,2,2,2,1,1,1],[8,4,3,2,2,2,2,2,1],[8,4,3,3,1,1,1,1,1,1,1,1],[8,4,3,3,2,1,1,1,1,1,1],[8,4,3,3,2,2,1,1,1,1]]

theorem src96 : srows96.all sourceOK = true := by decide +kernel

def srows97 : List (List ℕ) := [[8,4,3,3,2,2,2,1,1],[8,4,3,3,2,2,2,2],[8,4,3,3,3,1,1,1,1,1],[8,4,3,3,3,2,1,1,1],[8,4,3,3,3,2,2,1],[8,4,3,3,3,3,1,1],[8,4,3,3,3,3,2],[8,4,4,1,1,1,1,1,1,1,1,1,1]]

theorem src97 : srows97.all sourceOK = true := by decide +kernel

def srows98 : List (List ℕ) := [[8,4,4,2,1,1,1,1,1,1,1,1],[8,4,4,2,2,1,1,1,1,1,1],[8,4,4,2,2,2,1,1,1,1],[8,4,4,2,2,2,2,1,1],[8,4,4,2,2,2,2,2],[8,4,4,3,1,1,1,1,1,1,1],[8,4,4,3,2,1,1,1,1,1],[8,4,4,3,2,2,1,1,1]]

theorem src98 : srows98.all sourceOK = true := by decide +kernel

def srows99 : List (List ℕ) := [[8,4,4,3,2,2,2,1],[8,4,4,3,3,1,1,1,1],[8,4,4,3,3,2,1,1],[8,4,4,3,3,2,2],[8,4,4,3,3,3,1],[8,4,4,4,1,1,1,1,1,1],[8,4,4,4,2,1,1,1,1],[8,4,4,4,2,2,1,1]]

theorem src99 : srows99.all sourceOK = true := by decide +kernel

def slab24 := srows96 ++ srows97 ++ srows98 ++ srows99

theorem slab_src24 : slab24.all sourceOK = true := by
  simp only [slab24,List.all_append,src96,src97,src98,src99,Bool.and_true]

def srows100 : List (List ℕ) := [[8,4,4,4,2,2,2],[8,4,4,4,3,1,1,1],[8,4,4,4,3,2,1],[8,4,4,4,3,3],[8,4,4,4,4,1,1],[8,4,4,4,4,2],[8,5,1,1,1,1,1,1,1,1,1,1,1,1,1],[8,5,2,1,1,1,1,1,1,1,1,1,1,1]]

theorem src100 : srows100.all sourceOK = true := by decide +kernel

def srows101 : List (List ℕ) := [[8,5,2,2,1,1,1,1,1,1,1,1,1],[8,5,2,2,2,1,1,1,1,1,1,1],[8,5,2,2,2,2,1,1,1,1,1],[8,5,2,2,2,2,2,1,1,1],[8,5,2,2,2,2,2,2,1],[8,5,3,1,1,1,1,1,1,1,1,1,1],[8,5,3,2,1,1,1,1,1,1,1,1],[8,5,3,2,2,1,1,1,1,1,1]]

theorem src101 : srows101.all sourceOK = true := by decide +kernel

def srows102 : List (List ℕ) := [[8,5,3,2,2,2,1,1,1,1],[8,5,3,2,2,2,2,1,1],[8,5,3,2,2,2,2,2],[8,5,3,3,1,1,1,1,1,1,1],[8,5,3,3,2,1,1,1,1,1],[8,5,3,3,2,2,1,1,1],[8,5,3,3,2,2,2,1],[8,5,3,3,3,1,1,1,1]]

theorem src102 : srows102.all sourceOK = true := by decide +kernel

def srows103 : List (List ℕ) := [[8,5,3,3,3,2,1,1],[8,5,3,3,3,2,2],[8,5,3,3,3,3,1],[8,5,4,1,1,1,1,1,1,1,1,1],[8,5,4,2,1,1,1,1,1,1,1],[8,5,4,2,2,1,1,1,1,1],[8,5,4,2,2,2,1,1,1],[8,5,4,2,2,2,2,1]]

theorem src103 : srows103.all sourceOK = true := by decide +kernel

def slab25 := srows100 ++ srows101 ++ srows102 ++ srows103

theorem slab_src25 : slab25.all sourceOK = true := by
  simp only [slab25,List.all_append,src100,src101,src102,src103,Bool.and_true]

def srows104 : List (List ℕ) := [[8,5,4,3,1,1,1,1,1,1],[8,5,4,3,2,1,1,1,1],[8,5,4,3,2,2,1,1],[8,5,4,3,2,2,2],[8,5,4,3,3,1,1,1],[8,5,4,3,3,2,1],[8,5,4,3,3,3],[8,5,4,4,1,1,1,1,1]]

theorem src104 : srows104.all sourceOK = true := by decide +kernel

def srows105 : List (List ℕ) := [[8,5,4,4,2,1,1,1],[8,5,4,4,2,2,1],[8,5,4,4,3,1,1],[8,5,4,4,3,2],[8,5,4,4,4,1],[8,5,5,1,1,1,1,1,1,1,1],[8,5,5,2,1,1,1,1,1,1],[8,5,5,2,2,1,1,1,1]]

theorem src105 : srows105.all sourceOK = true := by decide +kernel

def srows106 : List (List ℕ) := [[8,5,5,2,2,2,1,1],[8,5,5,2,2,2,2],[8,5,5,3,1,1,1,1,1],[8,5,5,3,2,1,1,1],[8,5,5,3,2,2,1],[8,5,5,3,3,1,1],[8,5,5,3,3,2],[8,5,5,4,1,1,1,1]]

theorem src106 : srows106.all sourceOK = true := by decide +kernel

def srows107 : List (List ℕ) := [[8,5,5,4,2,1,1],[8,5,5,4,2,2],[8,5,5,4,3,1],[8,5,5,4,4],[8,5,5,5,1,1,1],[8,5,5,5,2,1],[8,5,5,5,3],[8,6,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src107 : srows107.all sourceOK = true := by decide +kernel

def slab26 := srows104 ++ srows105 ++ srows106 ++ srows107

theorem slab_src26 : slab26.all sourceOK = true := by
  simp only [slab26,List.all_append,src104,src105,src106,src107,Bool.and_true]

def srows108 : List (List ℕ) := [[8,6,2,1,1,1,1,1,1,1,1,1,1],[8,6,2,2,1,1,1,1,1,1,1,1],[8,6,2,2,2,1,1,1,1,1,1],[8,6,2,2,2,2,1,1,1,1],[8,6,2,2,2,2,2,1,1],[8,6,2,2,2,2,2,2],[8,6,3,1,1,1,1,1,1,1,1,1],[8,6,3,2,1,1,1,1,1,1,1]]

theorem src108 : srows108.all sourceOK = true := by decide +kernel

def srows109 : List (List ℕ) := [[8,6,3,2,2,1,1,1,1,1],[8,6,3,2,2,2,1,1,1],[8,6,3,2,2,2,2,1],[8,6,3,3,1,1,1,1,1,1],[8,6,3,3,2,1,1,1,1],[8,6,3,3,2,2,1,1],[8,6,3,3,2,2,2],[8,6,3,3,3,1,1,1]]

theorem src109 : srows109.all sourceOK = true := by decide +kernel

def srows110 : List (List ℕ) := [[8,6,3,3,3,2,1],[8,6,3,3,3,3],[8,6,4,1,1,1,1,1,1,1,1],[8,6,4,2,1,1,1,1,1,1],[8,6,4,2,2,1,1,1,1],[8,6,4,2,2,2,1,1],[8,6,4,2,2,2,2],[8,6,4,3,1,1,1,1,1]]

theorem src110 : srows110.all sourceOK = true := by decide +kernel

def srows111 : List (List ℕ) := [[8,6,4,3,2,1,1,1],[8,6,4,3,2,2,1],[8,6,4,3,3,1,1],[8,6,4,3,3,2],[8,6,4,4,1,1,1,1],[8,6,4,4,2,1,1],[8,6,4,4,2,2],[8,6,4,4,3,1]]

theorem src111 : srows111.all sourceOK = true := by decide +kernel

def slab27 := srows108 ++ srows109 ++ srows110 ++ srows111

theorem slab_src27 : slab27.all sourceOK = true := by
  simp only [slab27,List.all_append,src108,src109,src110,src111,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
