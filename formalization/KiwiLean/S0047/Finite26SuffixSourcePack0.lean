import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows16 : List (List ℕ) := [[5,5,5,4,4,2,1],[5,5,5,4,4,3],[5,5,5,5,1,1,1,1,1,1],[5,5,5,5,2,1,1,1,1],[5,5,5,5,2,2,1,1],[5,5,5,5,2,2,2],[5,5,5,5,3,1,1,1],[5,5,5,5,3,2,1]]

theorem src16 : srows16.all sourceOK = true := by decide +kernel

def srows17 : List (List ℕ) := [[5,5,5,5,3,3],[5,5,5,5,4,1,1],[5,5,5,5,4,2],[5,5,5,5,5,1],[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src17 : srows17.all sourceOK = true := by decide +kernel

def srows18 : List (List ℕ) := [[6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,2,1,1,1,1],[6,2,2,2,2,2,2,2,2,2,1,1],[6,2,2,2,2,2,2,2,2,2,2],[6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

theorem src18 : srows18.all sourceOK = true := by decide +kernel

def srows19 : List (List ℕ) := [[6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,2,1,1,1,1,1,1,1],[6,3,2,2,2,2,2,2,1,1,1,1,1],[6,3,2,2,2,2,2,2,2,1,1,1],[6,3,2,2,2,2,2,2,2,2,1]]

theorem src19 : srows19.all sourceOK = true := by decide +kernel

def slab4 := srows16 ++ srows17 ++ srows18 ++ srows19

theorem slab_src4 : slab4.all sourceOK = true := by
  simp only [slab4,List.all_append,src16,src17,src18,src19,Bool.and_true]

def srows20 : List (List ℕ) := [[6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,2,1,1,1,1,1,1],[6,3,3,2,2,2,2,2,1,1,1,1],[6,3,3,2,2,2,2,2,2,1,1],[6,3,3,2,2,2,2,2,2,2]]

theorem src20 : srows20.all sourceOK = true := by decide +kernel

def srows21 : List (List ℕ) := [[6,3,3,3,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,3,2,1,1,1,1,1,1,1,1,1],[6,3,3,3,2,2,1,1,1,1,1,1,1],[6,3,3,3,2,2,2,1,1,1,1,1],[6,3,3,3,2,2,2,2,1,1,1],[6,3,3,3,2,2,2,2,2,1],[6,3,3,3,3,1,1,1,1,1,1,1,1],[6,3,3,3,3,2,1,1,1,1,1,1]]

theorem src21 : srows21.all sourceOK = true := by decide +kernel

def srows22 : List (List ℕ) := [[6,3,3,3,3,2,2,1,1,1,1],[6,3,3,3,3,2,2,2,1,1],[6,3,3,3,3,2,2,2,2],[6,3,3,3,3,3,1,1,1,1,1],[6,3,3,3,3,3,2,1,1,1],[6,3,3,3,3,3,2,2,1],[6,3,3,3,3,3,3,1,1],[6,3,3,3,3,3,3,2]]

theorem src22 : srows22.all sourceOK = true := by decide +kernel

def srows23 : List (List ℕ) := [[6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,2,1,1,1,1,1,1],[6,4,2,2,2,2,2,2,1,1,1,1],[6,4,2,2,2,2,2,2,2,1,1]]

theorem src23 : srows23.all sourceOK = true := by decide +kernel

def slab5 := srows20 ++ srows21 ++ srows22 ++ srows23

theorem slab_src5 : slab5.all sourceOK = true := by
  simp only [slab5,List.all_append,src20,src21,src22,src23,Bool.and_true]

def srows24 : List (List ℕ) := [[6,4,2,2,2,2,2,2,2,2],[6,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,2,1,1,1,1,1,1,1],[6,4,3,2,2,2,2,1,1,1,1,1],[6,4,3,2,2,2,2,2,1,1,1],[6,4,3,2,2,2,2,2,2,1]]

theorem src24 : srows24.all sourceOK = true := by decide +kernel

def srows25 : List (List ℕ) := [[6,4,3,3,1,1,1,1,1,1,1,1,1,1],[6,4,3,3,2,1,1,1,1,1,1,1,1],[6,4,3,3,2,2,1,1,1,1,1,1],[6,4,3,3,2,2,2,1,1,1,1],[6,4,3,3,2,2,2,2,1,1],[6,4,3,3,2,2,2,2,2],[6,4,3,3,3,1,1,1,1,1,1,1],[6,4,3,3,3,2,1,1,1,1,1]]

theorem src25 : srows25.all sourceOK = true := by decide +kernel

def srows26 : List (List ℕ) := [[6,4,3,3,3,2,2,1,1,1],[6,4,3,3,3,2,2,2,1],[6,4,3,3,3,3,1,1,1,1],[6,4,3,3,3,3,2,1,1],[6,4,3,3,3,3,2,2],[6,4,3,3,3,3,3,1],[6,4,4,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,4,2,1,1,1,1,1,1,1,1,1,1]]

theorem src26 : srows26.all sourceOK = true := by decide +kernel

def srows27 : List (List ℕ) := [[6,4,4,2,2,1,1,1,1,1,1,1,1],[6,4,4,2,2,2,1,1,1,1,1,1],[6,4,4,2,2,2,2,1,1,1,1],[6,4,4,2,2,2,2,2,1,1],[6,4,4,2,2,2,2,2,2],[6,4,4,3,1,1,1,1,1,1,1,1,1],[6,4,4,3,2,1,1,1,1,1,1,1],[6,4,4,3,2,2,1,1,1,1,1]]

theorem src27 : srows27.all sourceOK = true := by decide +kernel

def slab6 := srows24 ++ srows25 ++ srows26 ++ srows27

theorem slab_src6 : slab6.all sourceOK = true := by
  simp only [slab6,List.all_append,src24,src25,src26,src27,Bool.and_true]

def srows28 : List (List ℕ) := [[6,4,4,3,2,2,2,1,1,1],[6,4,4,3,2,2,2,2,1],[6,4,4,3,3,1,1,1,1,1,1],[6,4,4,3,3,2,1,1,1,1],[6,4,4,3,3,2,2,1,1],[6,4,4,3,3,2,2,2],[6,4,4,3,3,3,1,1,1],[6,4,4,3,3,3,2,1]]

theorem src28 : srows28.all sourceOK = true := by decide +kernel

def srows29 : List (List ℕ) := [[6,4,4,3,3,3,3],[6,4,4,4,1,1,1,1,1,1,1,1],[6,4,4,4,2,1,1,1,1,1,1],[6,4,4,4,2,2,1,1,1,1],[6,4,4,4,2,2,2,1,1],[6,4,4,4,2,2,2,2],[6,4,4,4,3,1,1,1,1,1],[6,4,4,4,3,2,1,1,1]]

theorem src29 : srows29.all sourceOK = true := by decide +kernel

def srows30 : List (List ℕ) := [[6,4,4,4,3,2,2,1],[6,4,4,4,3,3,1,1],[6,4,4,4,3,3,2],[6,4,4,4,4,1,1,1,1],[6,4,4,4,4,2,1,1],[6,4,4,4,4,2,2],[6,4,4,4,4,3,1],[6,4,4,4,4,4]]

theorem src30 : srows30.all sourceOK = true := by decide +kernel

def srows31 : List (List ℕ) := [[6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,2,1,1,1,1,1,1,1],[6,5,2,2,2,2,2,1,1,1,1,1],[6,5,2,2,2,2,2,2,1,1,1],[6,5,2,2,2,2,2,2,2,1]]

theorem src31 : srows31.all sourceOK = true := by decide +kernel

def slab7 := srows28 ++ srows29 ++ srows30 ++ srows31

theorem slab_src7 : slab7.all sourceOK = true := by
  simp only [slab7,List.all_append,src28,src29,src30,src31,Bool.and_true]

def srows32 : List (List ℕ) := [[6,5,3,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,3,2,1,1,1,1,1,1,1,1,1,1],[6,5,3,2,2,1,1,1,1,1,1,1,1],[6,5,3,2,2,2,1,1,1,1,1,1],[6,5,3,2,2,2,2,1,1,1,1],[6,5,3,2,2,2,2,2,1,1],[6,5,3,2,2,2,2,2,2],[6,5,3,3,1,1,1,1,1,1,1,1,1]]

theorem src32 : srows32.all sourceOK = true := by decide +kernel

def srows33 : List (List ℕ) := [[6,5,3,3,2,1,1,1,1,1,1,1],[6,5,3,3,2,2,1,1,1,1,1],[6,5,3,3,2,2,2,1,1,1],[6,5,3,3,2,2,2,2,1],[6,5,3,3,3,1,1,1,1,1,1],[6,5,3,3,3,2,1,1,1,1],[6,5,3,3,3,2,2,1,1],[6,5,3,3,3,2,2,2]]

theorem src33 : srows33.all sourceOK = true := by decide +kernel

def srows34 : List (List ℕ) := [[6,5,3,3,3,3,1,1,1],[6,5,3,3,3,3,2,1],[6,5,3,3,3,3,3],[6,5,4,1,1,1,1,1,1,1,1,1,1,1],[6,5,4,2,1,1,1,1,1,1,1,1,1],[6,5,4,2,2,1,1,1,1,1,1,1],[6,5,4,2,2,2,1,1,1,1,1],[6,5,4,2,2,2,2,1,1,1]]

theorem src34 : srows34.all sourceOK = true := by decide +kernel

def srows35 : List (List ℕ) := [[6,5,4,2,2,2,2,2,1],[6,5,4,3,1,1,1,1,1,1,1,1],[6,5,4,3,2,1,1,1,1,1,1],[6,5,4,3,2,2,1,1,1,1],[6,5,4,3,2,2,2,1,1],[6,5,4,3,2,2,2,2],[6,5,4,3,3,1,1,1,1,1],[6,5,4,3,3,2,1,1,1]]

theorem src35 : srows35.all sourceOK = true := by decide +kernel

def slab8 := srows32 ++ srows33 ++ srows34 ++ srows35

theorem slab_src8 : slab8.all sourceOK = true := by
  simp only [slab8,List.all_append,src32,src33,src34,src35,Bool.and_true]

def srows36 : List (List ℕ) := [[6,5,4,3,3,2,2,1],[6,5,4,3,3,3,1,1],[6,5,4,3,3,3,2],[6,5,4,4,1,1,1,1,1,1,1],[6,5,4,4,2,1,1,1,1,1],[6,5,4,4,2,2,1,1,1],[6,5,4,4,2,2,2,1],[6,5,4,4,3,1,1,1,1]]

theorem src36 : srows36.all sourceOK = true := by decide +kernel

def srows37 : List (List ℕ) := [[6,5,4,4,3,2,1,1],[6,5,4,4,3,2,2],[6,5,4,4,3,3,1],[6,5,4,4,4,1,1,1],[6,5,4,4,4,2,1],[6,5,4,4,4,3],[6,5,5,1,1,1,1,1,1,1,1,1,1],[6,5,5,2,1,1,1,1,1,1,1,1]]

theorem src37 : srows37.all sourceOK = true := by decide +kernel

def srows38 : List (List ℕ) := [[6,5,5,2,2,1,1,1,1,1,1],[6,5,5,2,2,2,1,1,1,1],[6,5,5,2,2,2,2,1,1],[6,5,5,2,2,2,2,2],[6,5,5,3,1,1,1,1,1,1,1],[6,5,5,3,2,1,1,1,1,1],[6,5,5,3,2,2,1,1,1],[6,5,5,3,2,2,2,1]]

theorem src38 : srows38.all sourceOK = true := by decide +kernel

def srows39 : List (List ℕ) := [[6,5,5,3,3,1,1,1,1],[6,5,5,3,3,2,1,1],[6,5,5,3,3,2,2],[6,5,5,3,3,3,1],[6,5,5,4,1,1,1,1,1,1],[6,5,5,4,2,1,1,1,1],[6,5,5,4,2,2,1,1],[6,5,5,4,2,2,2]]

theorem src39 : srows39.all sourceOK = true := by decide +kernel

def slab9 := srows36 ++ srows37 ++ srows38 ++ srows39

theorem slab_src9 : slab9.all sourceOK = true := by
  simp only [slab9,List.all_append,src36,src37,src38,src39,Bool.and_true]

def srows40 : List (List ℕ) := [[6,5,5,4,3,1,1,1],[6,5,5,4,3,2,1],[6,5,5,4,3,3],[6,5,5,4,4,1,1],[6,5,5,4,4,2],[6,5,5,5,1,1,1,1,1],[6,5,5,5,2,1,1,1],[6,5,5,5,2,2,1]]

theorem src40 : srows40.all sourceOK = true := by decide +kernel

def srows41 : List (List ℕ) := [[6,5,5,5,3,1,1],[6,5,5,5,3,2],[6,5,5,5,4,1],[6,5,5,5,5],[6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,2,1,1,1,1,1,1,1,1,1,1],[6,6,2,2,2,1,1,1,1,1,1,1,1]]

theorem src41 : srows41.all sourceOK = true := by decide +kernel

def srows42 : List (List ℕ) := [[6,6,2,2,2,2,1,1,1,1,1,1],[6,6,2,2,2,2,2,1,1,1,1],[6,6,2,2,2,2,2,2,1,1],[6,6,2,2,2,2,2,2,2],[6,6,3,1,1,1,1,1,1,1,1,1,1,1],[6,6,3,2,1,1,1,1,1,1,1,1,1],[6,6,3,2,2,1,1,1,1,1,1,1],[6,6,3,2,2,2,1,1,1,1,1]]

theorem src42 : srows42.all sourceOK = true := by decide +kernel

def srows43 : List (List ℕ) := [[6,6,3,2,2,2,2,1,1,1],[6,6,3,2,2,2,2,2,1],[6,6,3,3,1,1,1,1,1,1,1,1],[6,6,3,3,2,1,1,1,1,1,1],[6,6,3,3,2,2,1,1,1,1],[6,6,3,3,2,2,2,1,1],[6,6,3,3,2,2,2,2],[6,6,3,3,3,1,1,1,1,1]]

theorem src43 : srows43.all sourceOK = true := by decide +kernel

def slab10 := srows40 ++ srows41 ++ srows42 ++ srows43

theorem slab_src10 : slab10.all sourceOK = true := by
  simp only [slab10,List.all_append,src40,src41,src42,src43,Bool.and_true]

def srows44 : List (List ℕ) := [[6,6,3,3,3,2,1,1,1],[6,6,3,3,3,2,2,1],[6,6,3,3,3,3,1,1],[6,6,3,3,3,3,2],[6,6,4,1,1,1,1,1,1,1,1,1,1],[6,6,4,2,1,1,1,1,1,1,1,1],[6,6,4,2,2,1,1,1,1,1,1],[6,6,4,2,2,2,1,1,1,1]]

theorem src44 : srows44.all sourceOK = true := by decide +kernel

def srows45 : List (List ℕ) := [[6,6,4,2,2,2,2,1,1],[6,6,4,2,2,2,2,2],[6,6,4,3,1,1,1,1,1,1,1],[6,6,4,3,2,1,1,1,1,1],[6,6,4,3,2,2,1,1,1],[6,6,4,3,2,2,2,1],[6,6,4,3,3,1,1,1,1],[6,6,4,3,3,2,1,1]]

theorem src45 : srows45.all sourceOK = true := by decide +kernel

def srows46 : List (List ℕ) := [[6,6,4,3,3,2,2],[6,6,4,3,3,3,1],[6,6,4,4,1,1,1,1,1,1],[6,6,4,4,2,1,1,1,1],[6,6,4,4,2,2,1,1],[6,6,4,4,2,2,2],[6,6,4,4,3,1,1,1],[6,6,4,4,3,2,1]]

theorem src46 : srows46.all sourceOK = true := by decide +kernel

def srows47 : List (List ℕ) := [[6,6,4,4,3,3],[6,6,4,4,4,1,1],[6,6,4,4,4,2],[6,6,5,1,1,1,1,1,1,1,1,1],[6,6,5,2,1,1,1,1,1,1,1],[6,6,5,2,2,1,1,1,1,1],[6,6,5,2,2,2,1,1,1],[6,6,5,2,2,2,2,1]]

theorem src47 : srows47.all sourceOK = true := by decide +kernel

def slab11 := srows44 ++ srows45 ++ srows46 ++ srows47

theorem slab_src11 : slab11.all sourceOK = true := by
  simp only [slab11,List.all_append,src44,src45,src46,src47,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
