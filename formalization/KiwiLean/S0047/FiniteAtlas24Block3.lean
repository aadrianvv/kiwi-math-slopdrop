import KiwiLean.S0047.FiniteAtlas24Tree5
import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows20 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,2,2,1]]
theorem src20 : rows20.all sourceCheck = true := by
  simp only [rows20,List.all_cons,List.all_nil,Bool.and_true]
  exact pass13981012
theorem norm20 : (rows20.map (sourceTerm 24 X)).sum = (4580654215921181798400 : ℤ) := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 24 X true)).sum = (59810257937124372211934400000000 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 24 X false)).sum = (80312151899320400091203794022400 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by decide +kernel

def rows21 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem norm21 : (rows21.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem norm22 : (rows22.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem norm23 : (rows23.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by decide +kernel
theorem norm24 : (rows24.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[3,3,2,2,2,2,2,1,1,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,1,1,1,1,1,1],[3,3,2,2,2,2,2,2,2,1,1,1,1],[3,3,2,2,2,2,2,2,2,2,1,1]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem norm25 : (rows25.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[3,3,2,2,2,2,2,2,2,2,2]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem norm26 : (rows26.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by decide +kernel

def rows27 : List (List ℕ) := [[3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem norm27 : (rows27.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[3,3,3,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem norm28 : (rows28.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[3,3,3,2,2,2,2,1,1,1,1,1,1,1],[3,3,3,2,2,2,2,2,1,1,1,1,1],[3,3,3,2,2,2,2,2,2,1,1,1],[3,3,3,2,2,2,2,2,2,2,1],[3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem norm29 : (rows29.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by decide +kernel

def rows30 : List (List ℕ) := [[3,3,3,3,2,1,1,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,1,1,1,1,1,1,1,1],[3,3,3,3,2,2,2,1,1,1,1,1,1],[3,3,3,3,2,2,2,2,1,1,1,1],[3,3,3,3,2,2,2,2,2,1,1],[3,3,3,3,2,2,2,2,2,2],[3,3,3,3,3,1,1,1,1,1,1,1,1,1],[3,3,3,3,3,2,1,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem norm30 : (rows30.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[3,3,3,3,3,2,2,1,1,1,1,1],[3,3,3,3,3,2,2,2,1,1,1],[3,3,3,3,3,2,2,2,2,1],[3,3,3,3,3,3,1,1,1,1,1,1],[3,3,3,3,3,3,2,1,1,1,1],[3,3,3,3,3,3,2,2,1,1],[3,3,3,3,3,3,2,2,2],[3,3,3,3,3,3,3,1,1,1],[3,3,3,3,3,3,3,2,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem norm31 : (rows31.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[3,3,3,3,3,3,3,3],[4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,1,1],[4,2,2,2,2,2,2,2,2,2,2]]
theorem src32 : rows32.all sourceCheck = true := by
  simp only [rows32,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass16771752,by decide +kernel,pass16689832,by decide +kernel,pass15379112,by decide +kernel⟩
theorem norm32 : (rows32.map (sourceTerm 24 X)).sum = (11072979082303840880640 : ℤ) := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 24 X true)).sum = (1218626815057077422302061017135104 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 24 X false)).sum = (1222756811783344798487077404801024 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem norm33 : (rows33.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 24 X true)).sum = (6224101314963726458880 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 24 X false)).sum = (6224101314963726458880 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem norm34 : (rows34.map (sourceTerm 24 X)).sum = (5207091296178803834880 : ℤ) := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 24 X true)).sum = (1371567417542836092781768426291200 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 24 X false)).sum = (1371431127051936448031333415813120 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,1,1,1,1,1],[4,3,2,2,2,2,2,2,2,1,1,1],[4,3,2,2,2,2,2,2,2,2,1]]
theorem src35 : rows35.all sourceCheck = true := by
  simp only [rows35,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass16733512,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm35 : (rows35.map (sourceTerm 24 X)).sum = (7977193736570221363200 : ℤ) := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 24 X true)).sum = (1446432454652686853318481715200 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 24 X false)).sum = (1237637258156598094234543104000 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

def rows36 : List (List ℕ) := [[4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,1,1,1,1],[4,3,3,2,2,2,2,2,2,1,1]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem norm36 : (rows36.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by decide +kernel

def rows37 : List (List ℕ) := [[4,3,3,2,2,2,2,2,2,2],[4,3,3,3,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,1,1,1,1,1],[4,3,3,3,2,2,2,2,1,1,1],[4,3,3,3,2,2,2,2,2,1],[4,3,3,3,3,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,1,1,1,1,1,1],[4,3,3,3,3,2,2,1,1,1,1],[4,3,3,3,3,2,2,2,1,1],[4,3,3,3,3,2,2,2,2],[4,3,3,3,3,3,1,1,1,1,1],[4,3,3,3,3,3,2,1,1,1],[4,3,3,3,3,3,2,2,1],[4,3,3,3,3,3,3,1,1]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem norm37 : (rows37.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[4,3,3,3,3,3,3,2],[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem norm38 : (rows38.map (sourceTerm 24 X)).sum = (729810627021805412160 : ℤ) := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 24 X true)).sum = (574753112237445255663893367186240 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 24 X false)).sum = (574760884160128476338786314647360 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,1,1,1,1,1,1],[4,4,2,2,2,2,2,2,1,1,1,1]]
theorem src39 : rows39.all sourceCheck = true := by decide +kernel
theorem norm39 : (rows39.map (sourceTerm 24 X)).sum = (9366775702156855382400 : ℤ) := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 24 X true)).sum = (2119374168153827539962381897600 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 24 X false)).sum = (2219123135698058793320008214400 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel


#print axioms trg39
end
end KiwiLean.S0047.FiniteAtlas24
