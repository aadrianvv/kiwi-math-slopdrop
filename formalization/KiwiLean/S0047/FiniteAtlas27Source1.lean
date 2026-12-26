import KiwiLean.S0047.FiniteAtlas27Tree5
import KiwiLean.S0047.FiniteAtlas27Data
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem norm6 : (rows6.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 27 X true)).sum = (26299664173407760199025017066010000000000 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 27 X false)).sum = (26299664173407760199025017066010000000000 : ℤ) := by decide +kernel

def rows7 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by
  simp only [rows7,List.all_cons,List.all_nil,Bool.and_true]
  exact pass133868202
theorem norm7 : (rows7.map (sourceTerm 27 X)).sum = (1476897440649190560000000 : ℤ) := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 27 X true)).sum = (94716487892854461003685670270916000000000 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 27 X false)).sum = (94641101658793018108190238383556000000000 : ℤ) := by decide +kernel

def rows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem norm8 : (rows8.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 27 X true)).sum = (180750419228147879186026480926396000000000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 27 X false)).sum = (180750419228147879186026480926396000000000 : ℤ) := by decide +kernel

def rows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,1,1,1]]
theorem src9 : rows9.all sourceCheck = true := by
  simp only [rows9,List.all_cons,List.all_nil,Bool.and_true]
  exact pass128625322
theorem norm9 : (rows9.map (sourceTerm 27 X)).sum = (31589195258329909200000000 : ℤ) := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 27 X true)).sum = (151432642052706720878021610690930000000000 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 27 X false)).sum = (149820214268614747835480428655730000000000 : ℤ) := by decide +kernel

def rows10 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2,1],[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem norm10 : (rows10.map (sourceTerm 27 X)).sum = (2254719866639859178560000 : ℤ) := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 27 X true)).sum = (869053849696443581197163203352868312649920000 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 27 X false)).sum = (869053849873503779182498814423227401904320000 : ℤ) := by decide +kernel

def rows11 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem norm11 : (rows11.map (sourceTerm 27 X)).sum = (3872872859581282677120000 : ℤ) := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 27 X true)).sum = (80430121828269518895906192963375569280000 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 27 X false)).sum = (80430425959902647857469646397790878080000 : ℤ) := by decide +kernel

def rows12 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem norm12 : (rows12.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 27 X true)).sum = (4552144127553877289961926400000 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 27 X false)).sum = (4552144127553877289961926400000 : ℤ) := by decide +kernel

def rows13 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by
  simp only [rows13,List.all_cons,List.all_nil,Bool.and_true]
  exact pass134217044
theorem norm13 : (rows13.map (sourceTerm 27 X)).sum = (10221902566221177703872000 : ℤ) := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 27 X true)).sum = (230886634189410700477083642626739648000 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 27 X false)).sum = (231689346809696944428319001363348928000 : ℤ) := by decide +kernel

def rows14 : List (List ℕ) := [[3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem norm14 : (rows14.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 27 X true)).sum = (4178868309094459352185048435200000 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 27 X false)).sum = (4178868309094459352185048435200000 : ℤ) := by decide +kernel

#print axioms neg14
end
end KiwiLean.S0047.FiniteAtlas27
