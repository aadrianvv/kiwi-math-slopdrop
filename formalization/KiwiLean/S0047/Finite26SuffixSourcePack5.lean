import KiwiLean.S0047.Finite26SuffixInputs

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def srows176 : List (List ℕ) := [[10,7,3,3,2,1],[10,7,3,3,3],[10,7,4,1,1,1,1,1],[10,7,4,2,1,1,1],[10,7,4,2,2,1],[10,7,4,3,1,1],[10,7,4,3,2],[10,7,4,4,1]]

theorem src176 : srows176.all sourceOK = true := by decide +kernel

def srows177 : List (List ℕ) := [[10,7,5,1,1,1,1],[10,7,5,2,1,1],[10,7,5,2,2],[10,7,5,3,1],[10,7,5,4],[10,7,6,1,1,1],[10,7,6,2,1],[10,7,6,3]]

theorem src177 : srows177.all sourceOK = true := by decide +kernel

def srows178 : List (List ℕ) := [[10,7,7,1,1],[10,7,7,2],[10,8,1,1,1,1,1,1,1,1],[10,8,2,1,1,1,1,1,1],[10,8,2,2,1,1,1,1],[10,8,2,2,2,1,1],[10,8,2,2,2,2],[10,8,3,1,1,1,1,1]]

theorem src178 : srows178.all sourceOK = true := by decide +kernel

def srows179 : List (List ℕ) := [[10,8,3,2,1,1,1],[10,8,3,2,2,1],[10,8,3,3,1,1],[10,8,3,3,2],[10,8,4,1,1,1,1],[10,8,4,2,1,1],[10,8,4,2,2],[10,8,4,3,1]]

theorem src179 : srows179.all sourceOK = true := by decide +kernel

def slab44 := srows176 ++ srows177 ++ srows178 ++ srows179

theorem slab_src44 : slab44.all sourceOK = true := by
  simp only [slab44,List.all_append,src176,src177,src178,src179,Bool.and_true]

def srows180 : List (List ℕ) := [[10,8,4,4],[10,8,5,1,1,1],[10,8,5,2,1],[10,8,5,3],[10,8,6,1,1],[10,8,6,2],[10,8,7,1],[10,8,8]]

theorem src180 : srows180.all sourceOK = true := by decide +kernel

def srows181 : List (List ℕ) := [[10,9,1,1,1,1,1,1,1],[10,9,2,1,1,1,1,1],[10,9,2,2,1,1,1],[10,9,2,2,2,1],[10,9,3,1,1,1,1],[10,9,3,2,1,1],[10,9,3,2,2],[10,9,3,3,1]]

theorem src181 : srows181.all sourceOK = true := by decide +kernel

def srows182 : List (List ℕ) := [[10,9,4,1,1,1],[10,9,4,2,1],[10,9,4,3],[10,9,5,1,1],[10,9,5,2],[10,9,6,1],[10,9,7],[10,10,1,1,1,1,1,1]]

theorem src182 : srows182.all sourceOK = true := by decide +kernel

def srows183 : List (List ℕ) := [[10,10,2,1,1,1,1],[10,10,2,2,1,1],[10,10,2,2,2],[10,10,3,1,1,1],[10,10,3,2,1],[10,10,3,3],[10,10,4,1,1],[10,10,4,2]]

theorem src183 : srows183.all sourceOK = true := by decide +kernel

def slab45 := srows180 ++ srows181 ++ srows182 ++ srows183

theorem slab_src45 : slab45.all sourceOK = true := by
  simp only [slab45,List.all_append,src180,src181,src182,src183,Bool.and_true]

def srows184 : List (List ℕ) := [[10,10,5,1],[10,10,6],[11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[11,2,2,1,1,1,1,1,1,1,1,1,1,1],[11,2,2,2,1,1,1,1,1,1,1,1,1],[11,2,2,2,2,1,1,1,1,1,1,1],[11,2,2,2,2,2,1,1,1,1,1]]

theorem src184 : srows184.all sourceOK = true := by decide +kernel

def srows185 : List (List ℕ) := [[11,2,2,2,2,2,2,1,1,1],[11,2,2,2,2,2,2,2,1],[11,3,1,1,1,1,1,1,1,1,1,1,1,1],[11,3,2,1,1,1,1,1,1,1,1,1,1],[11,3,2,2,1,1,1,1,1,1,1,1],[11,3,2,2,2,1,1,1,1,1,1],[11,3,2,2,2,2,1,1,1,1],[11,3,2,2,2,2,2,1,1]]

theorem src185 : srows185.all sourceOK = true := by decide +kernel

def srows186 : List (List ℕ) := [[11,3,2,2,2,2,2,2],[11,3,3,1,1,1,1,1,1,1,1,1],[11,3,3,2,1,1,1,1,1,1,1],[11,3,3,2,2,1,1,1,1,1],[11,3,3,2,2,2,1,1,1],[11,3,3,2,2,2,2,1],[11,3,3,3,1,1,1,1,1,1],[11,3,3,3,2,1,1,1,1]]

theorem src186 : srows186.all sourceOK = true := by decide +kernel

def srows187 : List (List ℕ) := [[11,3,3,3,2,2,1,1],[11,3,3,3,2,2,2],[11,3,3,3,3,1,1,1],[11,3,3,3,3,2,1],[11,3,3,3,3,3],[11,4,1,1,1,1,1,1,1,1,1,1,1],[11,4,2,1,1,1,1,1,1,1,1,1],[11,4,2,2,1,1,1,1,1,1,1]]

theorem src187 : srows187.all sourceOK = true := by decide +kernel

def slab46 := srows184 ++ srows185 ++ srows186 ++ srows187

theorem slab_src46 : slab46.all sourceOK = true := by
  simp only [slab46,List.all_append,src184,src185,src186,src187,Bool.and_true]

def srows188 : List (List ℕ) := [[11,4,2,2,2,1,1,1,1,1],[11,4,2,2,2,2,1,1,1],[11,4,2,2,2,2,2,1],[11,4,3,1,1,1,1,1,1,1,1],[11,4,3,2,1,1,1,1,1,1],[11,4,3,2,2,1,1,1,1],[11,4,3,2,2,2,1,1],[11,4,3,2,2,2,2]]

theorem src188 : srows188.all sourceOK = true := by decide +kernel

def srows189 : List (List ℕ) := [[11,4,3,3,1,1,1,1,1],[11,4,3,3,2,1,1,1],[11,4,3,3,2,2,1],[11,4,3,3,3,1,1],[11,4,3,3,3,2],[11,4,4,1,1,1,1,1,1,1],[11,4,4,2,1,1,1,1,1],[11,4,4,2,2,1,1,1]]

theorem src189 : srows189.all sourceOK = true := by decide +kernel

def srows190 : List (List ℕ) := [[11,4,4,2,2,2,1],[11,4,4,3,1,1,1,1],[11,4,4,3,2,1,1],[11,4,4,3,2,2],[11,4,4,3,3,1],[11,4,4,4,1,1,1],[11,4,4,4,2,1],[11,4,4,4,3]]

theorem src190 : srows190.all sourceOK = true := by decide +kernel

def srows191 : List (List ℕ) := [[11,5,1,1,1,1,1,1,1,1,1,1],[11,5,2,1,1,1,1,1,1,1,1],[11,5,2,2,1,1,1,1,1,1],[11,5,2,2,2,1,1,1,1],[11,5,2,2,2,2,1,1],[11,5,2,2,2,2,2],[11,5,3,1,1,1,1,1,1,1],[11,5,3,2,1,1,1,1,1]]

theorem src191 : srows191.all sourceOK = true := by decide +kernel

def slab47 := srows188 ++ srows189 ++ srows190 ++ srows191

theorem slab_src47 : slab47.all sourceOK = true := by
  simp only [slab47,List.all_append,src188,src189,src190,src191,Bool.and_true]

def srows192 : List (List ℕ) := [[11,5,3,2,2,1,1,1],[11,5,3,2,2,2,1],[11,5,3,3,1,1,1,1],[11,5,3,3,2,1,1],[11,5,3,3,2,2],[11,5,3,3,3,1],[11,5,4,1,1,1,1,1,1],[11,5,4,2,1,1,1,1]]

theorem src192 : srows192.all sourceOK = true := by decide +kernel

def srows193 : List (List ℕ) := [[11,5,4,2,2,1,1],[11,5,4,2,2,2],[11,5,4,3,1,1,1],[11,5,4,3,2,1],[11,5,4,3,3],[11,5,4,4,1,1],[11,5,4,4,2],[11,5,5,1,1,1,1,1]]

theorem src193 : srows193.all sourceOK = true := by decide +kernel

def srows194 : List (List ℕ) := [[11,5,5,2,1,1,1],[11,5,5,2,2,1],[11,5,5,3,1,1],[11,5,5,3,2],[11,5,5,4,1],[11,5,5,5],[11,6,1,1,1,1,1,1,1,1,1],[11,6,2,1,1,1,1,1,1,1]]

theorem src194 : srows194.all sourceOK = true := by decide +kernel

def srows195 : List (List ℕ) := [[11,6,2,2,1,1,1,1,1],[11,6,2,2,2,1,1,1],[11,6,2,2,2,2,1],[11,6,3,1,1,1,1,1,1],[11,6,3,2,1,1,1,1],[11,6,3,2,2,1,1],[11,6,3,2,2,2],[11,6,3,3,1,1,1]]

theorem src195 : srows195.all sourceOK = true := by decide +kernel

def slab48 := srows192 ++ srows193 ++ srows194 ++ srows195

theorem slab_src48 : slab48.all sourceOK = true := by
  simp only [slab48,List.all_append,src192,src193,src194,src195,Bool.and_true]

def srows196 : List (List ℕ) := [[11,6,3,3,2,1],[11,6,3,3,3],[11,6,4,1,1,1,1,1],[11,6,4,2,1,1,1],[11,6,4,2,2,1],[11,6,4,3,1,1],[11,6,4,3,2],[11,6,4,4,1]]

theorem src196 : srows196.all sourceOK = true := by decide +kernel

def srows197 : List (List ℕ) := [[11,6,5,1,1,1,1],[11,6,5,2,1,1],[11,6,5,2,2],[11,6,5,3,1],[11,6,5,4],[11,6,6,1,1,1],[11,6,6,2,1],[11,6,6,3]]

theorem src197 : srows197.all sourceOK = true := by decide +kernel

def srows198 : List (List ℕ) := [[11,7,1,1,1,1,1,1,1,1],[11,7,2,1,1,1,1,1,1],[11,7,2,2,1,1,1,1],[11,7,2,2,2,1,1],[11,7,2,2,2,2],[11,7,3,1,1,1,1,1],[11,7,3,2,1,1,1],[11,7,3,2,2,1]]

theorem src198 : srows198.all sourceOK = true := by decide +kernel

def srows199 : List (List ℕ) := [[11,7,3,3,1,1],[11,7,3,3,2],[11,7,4,1,1,1,1],[11,7,4,2,1,1],[11,7,4,2,2],[11,7,4,3,1],[11,7,4,4],[11,7,5,1,1,1]]

theorem src199 : srows199.all sourceOK = true := by decide +kernel

def slab49 := srows196 ++ srows197 ++ srows198 ++ srows199

theorem slab_src49 : slab49.all sourceOK = true := by
  simp only [slab49,List.all_append,src196,src197,src198,src199,Bool.and_true]

def srows200 : List (List ℕ) := [[11,7,5,2,1],[11,7,5,3],[11,7,6,1,1],[11,7,6,2],[11,7,7,1],[11,8,1,1,1,1,1,1,1],[11,8,2,1,1,1,1,1],[11,8,2,2,1,1,1]]

theorem src200 : srows200.all sourceOK = true := by decide +kernel

def srows201 : List (List ℕ) := [[11,8,2,2,2,1],[11,8,3,1,1,1,1],[11,8,3,2,1,1],[11,8,3,2,2],[11,8,3,3,1],[11,8,4,1,1,1],[11,8,4,2,1],[11,8,4,3]]

theorem src201 : srows201.all sourceOK = true := by decide +kernel

def srows202 : List (List ℕ) := [[11,8,5,1,1],[11,8,5,2],[11,8,6,1],[11,8,7],[11,9,1,1,1,1,1,1],[11,9,2,1,1,1,1],[11,9,2,2,1,1],[11,9,2,2,2]]

theorem src202 : srows202.all sourceOK = true := by decide +kernel

def srows203 : List (List ℕ) := [[11,9,3,1,1,1],[11,9,3,2,1],[11,9,3,3],[11,9,4,1,1],[11,9,4,2],[11,9,5,1],[11,9,6],[11,10,1,1,1,1,1]]

theorem src203 : srows203.all sourceOK = true := by decide +kernel

def slab50 := srows200 ++ srows201 ++ srows202 ++ srows203

theorem slab_src50 : slab50.all sourceOK = true := by
  simp only [slab50,List.all_append,src200,src201,src202,src203,Bool.and_true]

def srows204 : List (List ℕ) := [[11,10,2,1,1,1],[11,10,2,2,1],[11,10,3,1,1],[11,10,3,2],[11,10,4,1],[11,10,5],[11,11,1,1,1,1],[11,11,2,1,1]]

theorem src204 : srows204.all sourceOK = true := by decide +kernel

def srows205 : List (List ℕ) := [[11,11,2,2],[11,11,3,1],[11,11,4],[12,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[12,2,1,1,1,1,1,1,1,1,1,1,1,1],[12,2,2,1,1,1,1,1,1,1,1,1,1],[12,2,2,2,1,1,1,1,1,1,1,1],[12,2,2,2,2,1,1,1,1,1,1]]

theorem src205 : srows205.all sourceOK = true := by decide +kernel

def srows206 : List (List ℕ) := [[12,2,2,2,2,2,1,1,1,1],[12,2,2,2,2,2,2,1,1],[12,2,2,2,2,2,2,2],[12,3,1,1,1,1,1,1,1,1,1,1,1],[12,3,2,1,1,1,1,1,1,1,1,1],[12,3,2,2,1,1,1,1,1,1,1],[12,3,2,2,2,1,1,1,1,1],[12,3,2,2,2,2,1,1,1]]

theorem src206 : srows206.all sourceOK = true := by decide +kernel

def srows207 : List (List ℕ) := [[12,3,2,2,2,2,2,1],[12,3,3,1,1,1,1,1,1,1,1],[12,3,3,2,1,1,1,1,1,1],[12,3,3,2,2,1,1,1,1],[12,3,3,2,2,2,1,1],[12,3,3,2,2,2,2],[12,3,3,3,1,1,1,1,1],[12,3,3,3,2,1,1,1]]

theorem src207 : srows207.all sourceOK = true := by decide +kernel

def slab51 := srows204 ++ srows205 ++ srows206 ++ srows207

theorem slab_src51 : slab51.all sourceOK = true := by
  simp only [slab51,List.all_append,src204,src205,src206,src207,Bool.and_true]

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
