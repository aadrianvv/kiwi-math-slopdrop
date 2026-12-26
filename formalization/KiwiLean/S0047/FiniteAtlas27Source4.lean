import KiwiLean.S0047.FiniteAtlas27Tree14
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas27Data
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows33 : List (List ℕ) := [[4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,2,1,1,1],[4,2,2,2,2,2,2,2,2,2,2,2,1]]
theorem src33 : rows33.all sourceCheck = true := by
  simp only [rows33,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134130344,by decide +kernel,pass132819624,by decide +kernel,by decide +kernel⟩
theorem norm33 : (rows33.map (sourceTerm 27 X)).sum = (44956028761291904256000000 : ℤ) := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 27 X true)).sum = (523015736000920377533373837285504000000 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 27 X false)).sum = (530076412114952423236452160608384000000 : ℤ) := by decide +kernel

def rows34 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem norm34 : (rows34.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 27 X true)).sum = (7745745719162565354240000 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 27 X false)).sum = (7745745719162565354240000 : ℤ) := by decide +kernel

def rows35 : List (List ℕ) := [[4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem norm35 : (rows35.map (sourceTerm 27 X)).sum = (5720900201671111801344000 : ℤ) := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 27 X true)).sum = (461848742165161348755163945813257984000 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 27 X false)).sum = (461845444416771849717616202183618304000 : ℤ) := by decide +kernel

def rows36 : List (List ℕ) := [[4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,2,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,2,2,1,1,1,1],[4,3,2,2,2,2,2,2,2,2,2,1,1],[4,3,2,2,2,2,2,2,2,2,2,2]]
theorem src36 : rows36.all sourceCheck = true := by
  simp only [rows36,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134214984,by decide +kernel,pass134174024,by decide +kernel,pass133518664,by decide +kernel,pass123032904,by decide +kernel⟩
theorem norm36 : (rows36.map (sourceTerm 27 X)).sum = (39146030575608116160000000 : ℤ) := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 27 X true)).sum = (204720383840923348418147756428800000 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 27 X false)).sum = (182155096082838942717266041228800000 : ℤ) := by decide +kernel

def rows37 : List (List ℕ) := [[4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src37 : rows37.all sourceCheck = true := by
  simp only [rows37,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,pass134195784,by decide +kernel,pass133868104⟩
theorem norm37 : (rows37.map (sourceTerm 27 X)).sum = (9047696341348618297344000 : ℤ) := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 27 X true)).sum = (25849443980838255319567077212160000 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 27 X false)).sum = (25714307009231306510366376198144000 : ℤ) := by decide +kernel

def rows38 : List (List ℕ) := [[4,3,3,2,2,2,2,2,2,1,1,1,1,1],[4,3,3,2,2,2,2,2,2,2,1,1,1],[4,3,3,2,2,2,2,2,2,2,2,1],[4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,2,1,1,1,1,1,1],[4,3,3,3,2,2,2,2,2,1,1,1,1],[4,3,3,3,2,2,2,2,2,2,1,1],[4,3,3,3,2,2,2,2,2,2,2],[4,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem src38 : rows38.all sourceCheck = true := by
  simp only [rows38,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass128625224,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134042184,by decide +kernel,pass131420744,by decide +kernel,pass89477704,by decide +kernel⟩
theorem norm38 : (rows38.map (sourceTerm 27 X)).sum = (24329295337596380651520000 : ℤ) := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 27 X true)).sum = (4220850439644200278962149744640000 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 27 X false)).sum = (4038505297482360201661575290880000 : ℤ) := by decide +kernel

def rows39 : List (List ℕ) := [[4,3,3,3,3,2,1,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,2,1,1,1,1,1,1,1],[4,3,3,3,3,2,2,2,1,1,1,1,1],[4,3,3,3,3,2,2,2,2,1,1,1],[4,3,3,3,3,2,2,2,2,2,1],[4,3,3,3,3,3,1,1,1,1,1,1,1,1],[4,3,3,3,3,3,2,1,1,1,1,1,1],[4,3,3,3,3,3,2,2,1,1,1,1],[4,3,3,3,3,3,2,2,2,1,1],[4,3,3,3,3,3,2,2,2,2],[4,3,3,3,3,3,3,1,1,1,1,1],[4,3,3,3,3,3,3,2,1,1,1],[4,3,3,3,3,3,3,2,2,1],[4,3,3,3,3,3,3,3,1,1],[4,3,3,3,3,3,3,3,2]]
theorem src39 : rows39.all sourceCheck = true := by
  simp only [rows39,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134124104,by decide +kernel,pass132813384,by decide +kernel,by decide +kernel,by decide +kernel,pass133468744,by decide +kernel,pass122982984,by decide +kernel,by decide +kernel,pass128225864,by decide +kernel,by decide +kernel,pass86282824⟩
theorem norm39 : (rows39.map (sourceTerm 27 X)).sum = (2902880556830615961600000 : ℤ) := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 27 X true)).sum = (177688629634436152475443200000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 27 X false)).sum = (174826007096476375806566400000 : ℤ) := by decide +kernel

def rows40 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem norm40 : (rows40.map (sourceTerm 27 X)).sum = (50605538698528760314368000 : ℤ) := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 27 X true)).sum = (915499117502108449313421810657545280000000 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 27 X false)).sum = (915499046594158780669102616033363286528000 : ℤ) := by decide +kernel

def rows41 : List (List ℕ) := [[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,1,1,1,1,1,1,1,1,1]]
theorem src41 : rows41.all sourceCheck = true := by
  simp only [rows41,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134216328,by decide +kernel,pass134195848,by decide +kernel⟩
theorem norm41 : (rows41.map (sourceTerm 27 X)).sum = (130525718159345222697984000 : ℤ) := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 27 X true)).sum = (24817001572388522970275312185708032000 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 27 X false)).sum = (24634110306101586244718354442948096000 : ℤ) := by decide +kernel

#print axioms neg41
end
end KiwiLean.S0047.FiniteAtlas27
