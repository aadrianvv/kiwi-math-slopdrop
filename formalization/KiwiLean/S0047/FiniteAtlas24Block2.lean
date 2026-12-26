import KiwiLean.S0047.FiniteAtlas24Tree4
import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,1,1,1,1]]
theorem src9 : rows9.all sourceCheck = true := by
  simp only [rows9,List.all_cons,List.all_nil,Bool.and_true]
  exact pass16427690
theorem norm9 : (rows9.map (sourceTerm 24 X)).sum = (1753531692032327407200 : ℤ) := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 24 X true)).sum = (35095652528628284871995630624911200 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 24 X false)).sum = (34599242412516284564145430082536800 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,1,1]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem norm10 : (rows10.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 24 X true)).sum = (19007457544096677343549294205572800 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 24 X false)).sum = (19007457544096677343549294205572800 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2]]
theorem src11 : rows11.all sourceCheck = true := by
  simp only [rows11,List.all_cons,List.all_nil,Bool.and_true]
  exact pass11184810
theorem norm11 : (rows11.map (sourceTerm 24 X)).sum = (1771424872563269523600 : ℤ) := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 24 X true)).sum = (1844615414746976859714527908707600 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 24 X false)).sum = (1343139889286894916069937564880400 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem norm12 : (rows12.map (sourceTerm 24 X)).sum = (5068196785041891545088 : ℤ) := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 24 X true)).sum = (6345508548912183115646000137929518764032 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 24 X false)).sum = (6345508571596199015670790263038582476800 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem norm13 : (rows13.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 24 X true)).sum = (1064321324858797224468480 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 24 X false)).sum = (1064321324858797224468480 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem norm14 : (rows14.map (sourceTerm 24 X)).sum = (3112050657481863229440 : ℤ) := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 24 X true)).sum = (133243092313101920263233936672092160 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 24 X false)).sum = (133257021094794917941380933465600000 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem norm15 : (rows15.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 24 X true)).sum = (4125309455152698042039828480 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 24 X false)).sum = (4125309455152698042039828480 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem norm16 : (rows16.map (sourceTerm 24 X)).sum = (1423814026298891673600 : ℤ) := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 24 X true)).sum = (20360674256549266109120342630400 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 24 X false)).sum = (26733319475567811666569856000000 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem norm17 : (rows17.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 24 X true)).sum = (1689314221885029848215309762560 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 24 X false)).sum = (1689314221885029848215309762560 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src18 : rows18.all sourceCheck = true := by
  simp only [rows18,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass16766292,by decide +kernel⟩
theorem norm18 : (rows18.map (sourceTerm 24 X)).sum = (1682689303807781068800 : ℤ) := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 24 X true)).sum = (91587753428039919903558395289600 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 24 X false)).sum = (99119061414152746471453274726400 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by
  simp only [rows19,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass16602452,by decide +kernel⟩
theorem norm19 : (rows19.map (sourceTerm 24 X)).sum = (1526884738640393932800 : ℤ) := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 24 X true)).sum = (437930320853967113752026538291200 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 24 X false)).sum = (444764285508032456378449669632000 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel


#print axioms trg19
end
end KiwiLean.S0047.FiniteAtlas24
