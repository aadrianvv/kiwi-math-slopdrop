import KiwiLean.S0047.FiniteAtlas22Data
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem norm0 : (rows0.map (sourceTerm 22 X)).sum = (5592642279178240000 : ℤ) := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 22 X true)).sum = (31277647689303798919697817458442240000 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 22 X false)).sum = (31277647636400159012786846095114240000 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem norm1 : (rows1.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 22 X true)).sum = (1291900366490173440000 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 22 X false)).sum = (1291900366490173440000 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem norm2 : (rows2.map (sourceTerm 22 X)).sum = (112388026662912000 : ℤ) := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 22 X true)).sum = (576110115429686900962099200000 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 22 X false)).sum = (575046980082275292925132800000 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel


#print axioms trg2
end
end KiwiLean.S0047.FiniteAtlas22
