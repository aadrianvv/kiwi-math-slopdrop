import KiwiLean.S0047.FiniteAtlas22Data
namespace KiwiLean.S0047.FiniteAtlas22
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows3 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem norm3 : (rows3.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 22 X true)).sum = (6259257275644890316800000 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 22 X false)).sum = (6259257275644890316800000 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem norm4 : (rows4.map (sourceTerm 22 X)).sum = (148748858818560000 : ℤ) := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 22 X true)).sum = (1550315361061963431936000000 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 22 X false)).sum = (143224460076011618304000000 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem norm5 : (rows5.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 22 X true)).sum = (3417554472502110112972800000 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 22 X false)).sum = (3417554472502110112972800000 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem norm6 : (rows6.map (sourceTerm 22 X)).sum = (1585891679404032000 : ℤ) := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 22 X true)).sum = (45468134866959598957363200000 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 22 X false)).sum = (30466381107217066544332800000 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem norm7 : (rows7.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 22 X true)).sum = (241669923412649215131648000000 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 22 X false)).sum = (241669923412649215131648000000 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem norm8 : (rows8.map (sourceTerm 22 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 22 X true)).sum = (845844731944272252960768000000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 22 X false)).sum = (845844731944272252960768000000 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel


#print axioms trg8
end
end KiwiLean.S0047.FiniteAtlas22
