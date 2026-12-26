import KiwiLean.S0047.FiniteAtlas26Tree2
import KiwiLean.S0047.FiniteAtlas26Data
namespace KiwiLean.S0047.FiniteAtlas26
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem norm0 : (rows0.map (sourceTerm 26 X)).sum = (2212233386656116096000000 : ℤ) := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 26 X true)).sum = (4546759897831541415577356733491444262617600000000 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 26 X false)).sum = (4546759897818619811335755587931623114457600000000 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.and_true]
  exact pass67108778
theorem norm1 : (rows1.map (sourceTerm 26 X)).sum = (21900478632083251200000 : ℤ) := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 26 X true)).sum = (2988195842740064360916920728320000000 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 26 X false)).sum = (2860275651637093773855828376320000000 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem norm2 : (rows2.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 26 X true)).sum = (10703337312413238556583520000000000 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 26 X false)).sum = (10703337312413238556583520000000000 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel

def rows3 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.and_true]
  exact pass67107498
theorem norm3 : (rows3.map (sourceTerm 26 X)).sum = (462163587098653440000000 : ℤ) := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 26 X true)).sum = (3691426172028023999409840000000000000 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 26 X false)).sum = (991939308033836009345097600000000000 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem norm4 : (rows4.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 26 X true)).sum = (2782867701227442024711715200000000000 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 26 X false)).sum = (2782867701227442024711715200000000000 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by
  simp only [rows5,List.all_cons,List.all_nil,Bool.and_true]
  exact pass67087018
theorem norm5 : (rows5.map (sourceTerm 26 X)).sum = (157535727002580326400000 : ℤ) := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 26 X true)).sum = (23421044766911122034182881642240000000 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 26 X false)).sum = (22500882215112200487131201898240000000 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel


#print axioms trg5
end
end KiwiLean.S0047.FiniteAtlas26
