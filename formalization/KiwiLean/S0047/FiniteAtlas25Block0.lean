import KiwiLean.S0047.FiniteAtlas25Data
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem norm0 : (rows0.map (sourceTerm 25 X)).sum = (440307939047765337702400 : ℤ) := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 25 X true)).sum = (65732538223800891798842501606943830202698956800 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 25 X false)).sum = (65732538222909106855117506682159241049722060800 : ℤ) := by decide +kernel
theorem trg0 : rows0.all targetCheck = true := by decide +kernel

def rows1 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by decide +kernel
theorem norm1 : (rows1.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 25 X true)).sum = (681078352451871854454374400000 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 25 X false)).sum = (681078352451871854454374400000 : ℤ) := by decide +kernel
theorem trg1 : rows1.all targetCheck = true := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem norm2 : (rows2.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 25 X true)).sum = (29116099567317521777924505600000 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 25 X false)).sum = (29116099567317521777924505600000 : ℤ) := by decide +kernel
theorem trg2 : rows2.all targetCheck = true := by decide +kernel


#print axioms trg2
end
end KiwiLean.S0047.FiniteAtlas25
