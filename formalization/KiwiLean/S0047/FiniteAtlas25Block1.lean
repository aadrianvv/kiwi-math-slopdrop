import KiwiLean.S0047.FiniteAtlas25Data
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows3 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem norm3 : (rows3.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 25 X true)).sum = (791957908231036592359546552320000 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 25 X false)).sum = (791957908231036592359546552320000 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem norm4 : (rows4.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 25 X true)).sum = (168291055499095275876403642368000000 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 25 X false)).sum = (168291055499095275876403642368000000 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem norm5 : (rows5.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 25 X true)).sum = (22334697933193165098149886925209600000 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 25 X false)).sum = (22334697933193165098149886925209600000 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,1],[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem norm6 : (rows6.map (sourceTerm 25 X)).sum = (5573518215794497945600 : ℤ) := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 25 X true)).sum = (6755093299496415513695640588244117094400 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 25 X false)).sum = (6755093274956378537223573312938967040000 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem norm7 : (rows7.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 25 X true)).sum = (1287482707848529025433600 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 25 X false)).sum = (1287482707848529025433600 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem norm8 : (rows8.map (sourceTerm 25 X)).sum = (338811238907507638272000 : ℤ) := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 25 X true)).sum = (1137162381301128987589581122492694528000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 25 X false)).sum = (1137160889525196996787596755258572800000 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel


#print axioms trg8
end
end KiwiLean.S0047.FiniteAtlas25
