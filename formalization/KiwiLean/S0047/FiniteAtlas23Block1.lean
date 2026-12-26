import KiwiLean.S0047.FiniteAtlas23Data
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows3 : List (List ℕ) := [[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by decide +kernel
theorem norm3 : (rows3.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 23 X true)).sum = (1233554395238598472725913920 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 23 X false)).sum = (1233554395238598472725913920 : ℤ) := by decide +kernel
theorem trg3 : rows3.all targetCheck = true := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem norm4 : (rows4.map (sourceTerm 23 X)).sum = (13103666181233147520 : ℤ) := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 23 X true)).sum = (4125155964342275523620234056320 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 23 X false)).sum = (2629128292474693434445930250880 : ℤ) := by decide +kernel
theorem trg4 : rows4.all targetCheck = true := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by decide +kernel
theorem norm5 : (rows5.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 23 X true)).sum = (880757838200359309526302538880 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 23 X false)).sum = (880757838200359309526302538880 : ℤ) := by decide +kernel
theorem trg5 : rows5.all targetCheck = true := by decide +kernel

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem norm6 : (rows6.map (sourceTerm 23 X)).sum = (1983622936158864000 : ℤ) := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 23 X true)).sum = (11563365614803528117670748109440 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 23 X false)).sum = (11336898093271655969163761101440 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by decide +kernel
theorem norm7 : (rows7.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 23 X true)).sum = (89963122044750986615900902185600 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 23 X false)).sum = (89963122044750986615900902185600 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem norm8 : (rows8.map (sourceTerm 23 X)).sum = (14025616720315200 : ℤ) := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 23 X true)).sum = (404834849844528189234958917307200 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 23 X false)).sum = (404833248559022408320777554772800 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel


#print axioms trg8
end
end KiwiLean.S0047.FiniteAtlas23
