import KiwiLean.S0047.FiniteAtlas23Data
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem norm0 : (rows0.map (sourceTerm 23 X)).sum = (814654815720855810624 : ℤ) := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 23 X true)).sum = (663662468823685553468566235189093781132864 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 23 X false)).sum = (663662468730677525754608292103116233027136 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem norm1 : (rows1.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 23 X true)).sum = (206107668377376520087872 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 23 X false)).sum = (206107668377376520087872 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem norm2 : (rows2.map (sourceTerm 23 X)).sum = (129565842138927754560 : ℤ) := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 23 X true)).sum = (631940671153886467947445696086884160 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 23 X false)).sum = (631925878798641165018421105266603840 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel


#print axioms trg2
end
end KiwiLean.S0047.FiniteAtlas23
