import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows240 : List (List ℕ) := [[14,5,4,2,1],[14,5,4,3],[14,5,5,1,1],[14,5,5,2],[14,6,1,1,1,1,1,1],[14,6,2,1,1,1,1],[14,6,2,2,1,1],[14,6,2,2,2]]

theorem src240 : srows240.all sourceOK = true := by decide +kernel

def srows241 : List (List ℕ) := [[14,6,3,1,1,1],[14,6,3,2,1],[14,6,3,3],[14,6,4,1,1],[14,6,4,2],[14,6,5,1],[14,6,6],[14,7,1,1,1,1,1]]

theorem src241 : srows241.all sourceOK = true := by decide +kernel

def srows242 : List (List ℕ) := [[14,7,2,1,1,1],[14,7,2,2,1],[14,7,3,1,1],[14,7,3,2],[14,7,4,1],[14,7,5],[14,8,1,1,1,1],[14,8,2,1,1]]

theorem src242 : srows242.all sourceOK = true := by decide +kernel

def srows243 : List (List ℕ) := [[14,8,2,2],[14,8,3,1],[14,8,4],[14,9,1,1,1],[14,9,2,1],[14,9,3],[14,10,1,1],[14,10,2]]

theorem src243 : srows243.all sourceOK = true := by decide +kernel

def slab60 := srows240 ++ srows241 ++ srows242 ++ srows243

theorem slab_src60 : slab60.all sourceOK = true := by
  simp only [slab60,List.all_append,src240,src241,src242,src243,Bool.and_true]

def srows244 : List (List ℕ) := [[14,11,1],[14,12],[15,1,1,1,1,1,1,1,1,1,1,1],[15,2,1,1,1,1,1,1,1,1,1],[15,2,2,1,1,1,1,1,1,1],[15,2,2,2,1,1,1,1,1],[15,2,2,2,2,1,1,1],[15,2,2,2,2,2,1]]

theorem src244 : srows244.all sourceOK = true := by decide +kernel

def srows245 : List (List ℕ) := [[15,3,1,1,1,1,1,1,1,1],[15,3,2,1,1,1,1,1,1],[15,3,2,2,1,1,1,1],[15,3,2,2,2,1,1],[15,3,2,2,2,2],[15,3,3,1,1,1,1,1],[15,3,3,2,1,1,1],[15,3,3,2,2,1]]

theorem src245 : srows245.all sourceOK = true := by decide +kernel

def srows246 : List (List ℕ) := [[15,3,3,3,1,1],[15,3,3,3,2],[15,4,1,1,1,1,1,1,1],[15,4,2,1,1,1,1,1],[15,4,2,2,1,1,1],[15,4,2,2,2,1],[15,4,3,1,1,1,1],[15,4,3,2,1,1]]

theorem src246 : srows246.all sourceOK = true := by decide +kernel

def srows247 : List (List ℕ) := [[15,4,3,2,2],[15,4,3,3,1],[15,4,4,1,1,1],[15,4,4,2,1],[15,4,4,3],[15,5,1,1,1,1,1,1],[15,5,2,1,1,1,1],[15,5,2,2,1,1]]

theorem src247 : srows247.all sourceOK = true := by decide +kernel

def slab61 := srows244 ++ srows245 ++ srows246 ++ srows247

theorem slab_src61 : slab61.all sourceOK = true := by
  simp only [slab61,List.all_append,src244,src245,src246,src247,Bool.and_true]

def srows248 : List (List ℕ) := [[15,5,2,2,2],[15,5,3,1,1,1],[15,5,3,2,1],[15,5,3,3],[15,5,4,1,1],[15,5,4,2],[15,5,5,1],[15,6,1,1,1,1,1]]

theorem src248 : srows248.all sourceOK = true := by decide +kernel

def srows249 : List (List ℕ) := [[15,6,2,1,1,1],[15,6,2,2,1],[15,6,3,1,1],[15,6,3,2],[15,6,4,1],[15,6,5],[15,7,1,1,1,1],[15,7,2,1,1]]

theorem src249 : srows249.all sourceOK = true := by decide +kernel

def srows250 : List (List ℕ) := [[15,7,2,2],[15,7,3,1],[15,7,4],[15,8,1,1,1],[15,8,2,1],[15,8,3],[15,9,1,1],[15,9,2]]

theorem src250 : srows250.all sourceOK = true := by decide +kernel

def srows251 : List (List ℕ) := [[15,10,1],[15,11],[16,1,1,1,1,1,1,1,1,1,1],[16,2,1,1,1,1,1,1,1,1],[16,2,2,1,1,1,1,1,1],[16,2,2,2,1,1,1,1],[16,2,2,2,2,1,1],[16,2,2,2,2,2]]

theorem src251 : srows251.all sourceOK = true := by decide +kernel

def slab62 := srows248 ++ srows249 ++ srows250 ++ srows251

theorem slab_src62 : slab62.all sourceOK = true := by
  simp only [slab62,List.all_append,src248,src249,src250,src251,Bool.and_true]

def srows252 : List (List ℕ) := [[16,3,1,1,1,1,1,1,1],[16,3,2,1,1,1,1,1],[16,3,2,2,1,1,1],[16,3,2,2,2,1],[16,3,3,1,1,1,1],[16,3,3,2,1,1],[16,3,3,2,2],[16,3,3,3,1]]

theorem src252 : srows252.all sourceOK = true := by decide +kernel

def srows253 : List (List ℕ) := [[16,4,1,1,1,1,1,1],[16,4,2,1,1,1,1],[16,4,2,2,1,1],[16,4,2,2,2],[16,4,3,1,1,1],[16,4,3,2,1],[16,4,3,3],[16,4,4,1,1]]

theorem src253 : srows253.all sourceOK = true := by decide +kernel

def srows254 : List (List ℕ) := [[16,4,4,2],[16,5,1,1,1,1,1],[16,5,2,1,1,1],[16,5,2,2,1],[16,5,3,1,1],[16,5,3,2],[16,5,4,1],[16,5,5]]

theorem src254 : srows254.all sourceOK = true := by decide +kernel

def srows255 : List (List ℕ) := [[16,6,1,1,1,1],[16,6,2,1,1],[16,6,2,2],[16,6,3,1],[16,6,4],[16,7,1,1,1],[16,7,2,1],[16,7,3]]

theorem src255 : srows255.all sourceOK = true := by decide +kernel

def slab63 := srows252 ++ srows253 ++ srows254 ++ srows255

theorem slab_src63 : slab63.all sourceOK = true := by
  simp only [slab63,List.all_append,src252,src253,src254,src255,Bool.and_true]

def srows256 : List (List ℕ) := [[16,8,1,1],[16,8,2],[16,9,1],[16,10],[17,1,1,1,1,1,1,1,1,1],[17,2,1,1,1,1,1,1,1],[17,2,2,1,1,1,1,1],[17,2,2,2,1,1,1]]

theorem src256 : srows256.all sourceOK = true := by decide +kernel

def srows257 : List (List ℕ) := [[17,2,2,2,2,1],[17,3,1,1,1,1,1,1],[17,3,2,1,1,1,1],[17,3,2,2,1,1],[17,3,2,2,2],[17,3,3,1,1,1],[17,3,3,2,1],[17,3,3,3]]

theorem src257 : srows257.all sourceOK = true := by decide +kernel

def srows258 : List (List ℕ) := [[17,4,1,1,1,1,1],[17,4,2,1,1,1],[17,4,2,2,1],[17,4,3,1,1],[17,4,3,2],[17,4,4,1],[17,5,1,1,1,1],[17,5,2,1,1]]

theorem src258 : srows258.all sourceOK = true := by decide +kernel

def srows259 : List (List ℕ) := [[17,5,2,2],[17,5,3,1],[17,5,4],[17,6,1,1,1],[17,6,2,1],[17,6,3],[17,7,1,1],[17,7,2]]

theorem src259 : srows259.all sourceOK = true := by decide +kernel

def slab64 := srows256 ++ srows257 ++ srows258 ++ srows259

theorem slab_src64 : slab64.all sourceOK = true := by
  simp only [slab64,List.all_append,src256,src257,src258,src259,Bool.and_true]

def srows260 : List (List ℕ) := [[17,8,1],[17,9],[18,1,1,1,1,1,1,1,1],[18,2,1,1,1,1,1,1],[18,2,2,1,1,1,1],[18,2,2,2,1,1],[18,2,2,2,2],[18,3,1,1,1,1,1]]

theorem src260 : srows260.all sourceOK = true := by decide +kernel

def srows261 : List (List ℕ) := [[18,3,2,1,1,1],[18,3,2,2,1],[18,3,3,1,1],[18,3,3,2],[18,4,1,1,1,1],[18,4,2,1,1],[18,4,2,2],[18,4,3,1]]

theorem src261 : srows261.all sourceOK = true := by decide +kernel

def srows262 : List (List ℕ) := [[18,4,4],[18,5,1,1,1],[18,5,2,1],[18,5,3],[18,6,1,1],[18,6,2],[18,7,1],[18,8]]

theorem src262 : srows262.all sourceOK = true := by decide +kernel

def srows263 : List (List ℕ) := [[19,1,1,1,1,1,1,1],[19,2,1,1,1,1,1],[19,2,2,1,1,1],[19,2,2,2,1],[19,3,1,1,1,1],[19,3,2,1,1],[19,3,2,2],[19,3,3,1]]

theorem src263 : srows263.all sourceOK = true := by decide +kernel

def slab65 := srows260 ++ srows261 ++ srows262 ++ srows263

theorem slab_src65 : slab65.all sourceOK = true := by
  simp only [slab65,List.all_append,src260,src261,src262,src263,Bool.and_true]

def srows264 : List (List ℕ) := [[19,4,1,1,1],[19,4,2,1],[19,4,3],[19,5,1,1],[19,5,2],[19,6,1],[19,7],[20,1,1,1,1,1,1]]

theorem src264 : srows264.all sourceOK = true := by decide +kernel

def srows265 : List (List ℕ) := [[20,2,1,1,1,1],[20,2,2,1,1],[20,2,2,2],[20,3,1,1,1],[20,3,2,1],[20,3,3],[20,4,1,1],[20,4,2]]

theorem src265 : srows265.all sourceOK = true := by decide +kernel

def srows266 : List (List ℕ) := [[20,5,1],[20,6],[21,1,1,1,1,1],[21,2,1,1,1],[21,2,2,1],[21,3,1,1],[21,3,2],[21,4,1]]

theorem src266 : srows266.all sourceOK = true := by decide +kernel

def srows267 : List (List ℕ) := [[21,5],[22,1,1,1,1],[22,2,1,1],[22,2,2],[22,3,1],[22,4],[23,1,1,1],[23,2,1]]

theorem src267 : srows267.all sourceOK = true := by decide +kernel

def slab66 := srows264 ++ srows265 ++ srows266 ++ srows267

theorem slab_src66 : slab66.all sourceOK = true := by
  simp only [slab66,List.all_append,src264,src265,src266,src267,Bool.and_true]

def srows268 : List (List ℕ) := [[23,3],[24,1,1],[24,2],[25,1],[26]]

theorem src268 : srows268.all sourceOK = true := by decide +kernel

def slab67 := srows268

theorem slab_src67 : slab67.all sourceOK = true := by
  exact src268

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
