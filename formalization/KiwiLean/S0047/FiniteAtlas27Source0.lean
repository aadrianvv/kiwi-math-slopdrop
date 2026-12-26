import KiwiLean.S0047.FiniteAtlas27Tree2
import KiwiLean.S0047.FiniteAtlas27Data
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src0 : rows0.all sourceCheck = true := by decide +kernel
theorem norm0 : (rows0.map (sourceTerm 27 X)).sum = (244010794456358093324160000 : ℤ) := by decide +kernel
theorem pos0 : (rows0.map (finiteEnergyTerm 27 X true)).sum = (26517277096053301545097158708732522077518066176000000 : ℤ) := by decide +kernel
theorem neg0 : (rows0.map (finiteEnergyTerm 27 X false)).sum = (26517277096040846343836656933691561595361737216000000 : ℤ) := by decide +kernel

def rows1 : List (List ℕ) := [[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src1 : rows1.all sourceCheck = true := by
  simp only [rows1,List.all_cons,List.all_nil,Bool.and_true]
  exact pass134217642
theorem norm1 : (rows1.map (sourceTerm 27 X)).sum = (28604259783013946967936000 : ℤ) := by decide +kernel
theorem pos1 : (rows1.map (finiteEnergyTerm 27 X true)).sum = (3510708778067762829262504563001213911936000 : ℤ) := by decide +kernel
theorem neg1 : (rows1.map (finiteEnergyTerm 27 X false)).sum = (3509248712281333714556725421319719895936000 : ℤ) := by decide +kernel

def rows2 : List (List ℕ) := [[2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src2 : rows2.all sourceCheck = true := by decide +kernel
theorem norm2 : (rows2.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos2 : (rows2.map (finiteEnergyTerm 27 X true)).sum = (1298214603376771379631016885200000000 : ℤ) := by decide +kernel
theorem neg2 : (rows2.map (finiteEnergyTerm 27 X false)).sum = (1298214603376771379631016885200000000 : ℤ) := by decide +kernel

def rows3 : List (List ℕ) := [[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src3 : rows3.all sourceCheck = true := by
  simp only [rows3,List.all_cons,List.all_nil,Bool.and_true]
  exact pass134216362
theorem norm3 : (rows3.map (sourceTerm 27 X)).sum = (5771339947611323205120000 : ℤ) := by decide +kernel
theorem pos3 : (rows3.map (finiteEnergyTerm 27 X true)).sum = (361045626061252788268701817240512000000 : ℤ) := by decide +kernel
theorem neg3 : (rows3.map (finiteEnergyTerm 27 X false)).sum = (66455377501042960139296716921792000000 : ℤ) := by decide +kernel

def rows4 : List (List ℕ) := [[2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src4 : rows4.all sourceCheck = true := by decide +kernel
theorem norm4 : (rows4.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos4 : (rows4.map (finiteEnergyTerm 27 X true)).sum = (441392965148102269074545740968000000000 : ℤ) := by decide +kernel
theorem neg4 : (rows4.map (finiteEnergyTerm 27 X false)).sum = (441392965148102269074545740968000000000 : ℤ) := by decide +kernel

def rows5 : List (List ℕ) := [[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src5 : rows5.all sourceCheck = true := by
  simp only [rows5,List.all_cons,List.all_nil,Bool.and_true]
  exact pass134195882
theorem norm5 : (rows5.map (sourceTerm 27 X)).sum = (27634027445667904060800000 : ℤ) := by decide +kernel
theorem pos5 : (rows5.map (finiteEnergyTerm 27 X true)).sum = (5037747143339231346920715900359280000000 : ℤ) := by decide +kernel
theorem neg5 : (rows5.map (finiteEnergyTerm 27 X false)).sum = (3627205555452297722785325038074480000000 : ℤ) := by decide +kernel

#print axioms neg5
end
end KiwiLean.S0047.FiniteAtlas27
