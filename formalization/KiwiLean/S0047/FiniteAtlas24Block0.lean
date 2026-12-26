import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem norm0 : (rows0.map (sourceTerm 24 X)).sum = (5008803853967181878544 : ℤ) := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 24 X true)).sum = (25088116048225469433421332761022447872130768 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 24 X false)).sum = (25088116046807519068436287066571172423702480 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem norm1 : (rows1.map (sourceTerm 24 X)).sum = (277167011681978443872 : ℤ) := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 24 X true)).sum = (2409900338855319434759749609450926432 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 24 X false)).sum = (2409821875198758997448594202904373088 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem norm2 : (rows2.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 24 X true)).sum = (10112474452928502181867623360 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 24 X false)).sum = (10112474452928502181867623360 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel


#print axioms trg2
end
end KiwiLean.S0047.FiniteAtlas24
