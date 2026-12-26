import KiwiLean.S0047.FiniteAtlas26Tree3
import KiwiLean.S0047.FiniteAtlas26Data
namespace KiwiLean.S0047.FiniteAtlas26
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows6 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src6 : rows6.all sourceCheck = true := by decide +kernel
theorem norm6 : (rows6.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos6 : (rows6.map (finiteEnergyTerm 26 X true)).sum = (114793292675631983519358252000000000000 : ℤ) := by decide +kernel
theorem neg6 : (rows6.map (finiteEnergyTerm 26 X false)).sum = (114793292675631983519358252000000000000 : ℤ) := by decide +kernel
theorem trg6 : rows6.all targetCheck = true := by decide +kernel

def rows7 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]]
theorem src7 : rows7.all sourceCheck = true := by
  simp only [rows7,List.all_cons,List.all_nil,Bool.and_true]
  exact pass66759338
theorem norm7 : (rows7.map (sourceTerm 26 X)).sum = (1531597345858419840000000 : ℤ) := by decide +kernel
theorem pos7 : (rows7.map (finiteEnergyTerm 26 X true)).sum = (325909793905603867602889646400000000000 : ℤ) := by decide +kernel
theorem neg7 : (rows7.map (finiteEnergyTerm 26 X false)).sum = (316963769096447685895442760000000000000 : ℤ) := by decide +kernel
theorem trg7 : rows7.all targetCheck = true := by decide +kernel

def rows8 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]]
theorem src8 : rows8.all sourceCheck = true := by decide +kernel
theorem norm8 : (rows8.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos8 : (rows8.map (finiteEnergyTerm 26 X true)).sum = (438301662943322118892095144000000000000 : ℤ) := by decide +kernel
theorem neg8 : (rows8.map (finiteEnergyTerm 26 X false)).sum = (438301662943322118892095144000000000000 : ℤ) := by decide +kernel
theorem trg8 : rows8.all targetCheck = true := by decide +kernel

def rows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,1,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem norm9 : (rows9.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 26 X true)).sum = (219150831471661059446047572000000000000 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 26 X false)).sum = (219150831471661059446047572000000000000 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem norm10 : (rows10.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 26 X true)).sum = (16857756267050850726619044000000000000 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 26 X false)).sum = (16857756267050850726619044000000000000 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem norm11 : (rows11.map (sourceTerm 26 X)).sum = (2690405225117941968000000 : ℤ) := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 26 X true)).sum = (1391976975904900559171110361593160760672000000 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 26 X false)).sum = (1391976976149685595627106226542027999072000000 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel


#print axioms trg11
end
end KiwiLean.S0047.FiniteAtlas26
