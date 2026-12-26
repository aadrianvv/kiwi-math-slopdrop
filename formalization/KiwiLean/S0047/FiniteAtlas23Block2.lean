import KiwiLean.S0047.FiniteAtlas23Data
namespace KiwiLean.S0047.FiniteAtlas23
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows9 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,1,1,1,1,1]]
theorem src9 : rows9.all sourceCheck = true := by decide +kernel
theorem norm9 : (rows9.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos9 : (rows9.map (finiteEnergyTerm 23 X true)).sum = (944612781469885359466959472948800 : ℤ) := by decide +kernel
theorem neg9 : (rows9.map (finiteEnergyTerm 23 X false)).sum = (944612781469885359466959472948800 : ℤ) := by decide +kernel
theorem trg9 : rows9.all targetCheck = true := by decide +kernel

def rows10 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,1,1,1]]
theorem src10 : rows10.all sourceCheck = true := by decide +kernel
theorem norm10 : (rows10.map (sourceTerm 23 X)).sum = (294537951126619200 : ℤ) := by decide +kernel
theorem pos10 : (rows10.map (finiteEnergyTerm 23 X true)).sum = (944629595042513411259243082267200 : ℤ) := by decide +kernel
theorem neg10 : (rows10.map (finiteEnergyTerm 23 X false)).sum = (944595968046892012061434469044800 : ℤ) := by decide +kernel
theorem trg10 : rows10.all targetCheck = true := by decide +kernel

def rows11 : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,1]]
theorem src11 : rows11.all sourceCheck = true := by decide +kernel
theorem norm11 : (rows11.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos11 : (rows11.map (finiteEnergyTerm 23 X true)).sum = (257621667673605098036443492622400 : ℤ) := by decide +kernel
theorem neg11 : (rows11.map (finiteEnergyTerm 23 X false)).sum = (257621667673605098036443492622400 : ℤ) := by decide +kernel
theorem trg11 : rows11.all targetCheck = true := by decide +kernel

def rows12 : List (List ℕ) := [[3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src12 : rows12.all sourceCheck = true := by decide +kernel
theorem norm12 : (rows12.map (sourceTerm 23 X)).sum = (386627539589711636832 : ℤ) := by decide +kernel
theorem pos12 : (rows12.map (finiteEnergyTerm 23 X true)).sum = (42202386635886196508119740923158067808 : ℤ) := by decide +kernel
theorem neg12 : (rows12.map (finiteEnergyTerm 23 X false)).sum = (42202387146832064617363258928809903200 : ℤ) := by decide +kernel
theorem trg12 : rows12.all targetCheck = true := by decide +kernel

def rows13 : List (List ℕ) := [[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src13 : rows13.all sourceCheck = true := by decide +kernel
theorem norm13 : (rows13.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos13 : (rows13.map (finiteEnergyTerm 23 X true)).sum = (73459232522045210998080 : ℤ) := by decide +kernel
theorem neg13 : (rows13.map (finiteEnergyTerm 23 X false)).sum = (73459232522045210998080 : ℤ) := by decide +kernel
theorem trg13 : rows13.all targetCheck = true := by decide +kernel

def rows14 : List (List ℕ) := [[3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src14 : rows14.all sourceCheck = true := by decide +kernel
theorem norm14 : (rows14.map (sourceTerm 23 X)).sum = (282464232733214532000 : ℤ) := by decide +kernel
theorem pos14 : (rows14.map (finiteEnergyTerm 23 X true)).sum = (1549569382678655959265469577257120 : ℤ) := by decide +kernel
theorem neg14 : (rows14.map (finiteEnergyTerm 23 X false)).sum = (1549942672001907065390507343849120 : ℤ) := by decide +kernel
theorem trg14 : rows14.all targetCheck = true := by decide +kernel

def rows15 : List (List ℕ) := [[3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src15 : rows15.all sourceCheck = true := by decide +kernel
theorem norm15 : (rows15.map (sourceTerm 23 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos15 : (rows15.map (finiteEnergyTerm 23 X true)).sum = (224785251517458345654124800 : ℤ) := by decide +kernel
theorem neg15 : (rows15.map (finiteEnergyTerm 23 X false)).sum = (224785251517458345654124800 : ℤ) := by decide +kernel
theorem trg15 : rows15.all targetCheck = true := by decide +kernel

def rows16 : List (List ℕ) := [[3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src16 : rows16.all sourceCheck = true := by decide +kernel
theorem norm16 : (rows16.map (sourceTerm 23 X)).sum = (2652177333160555200 : ℤ) := by decide +kernel
theorem pos16 : (rows16.map (finiteEnergyTerm 23 X true)).sum = (71014530337627016572418226240 : ℤ) := by decide +kernel
theorem neg16 : (rows16.map (finiteEnergyTerm 23 X false)).sum = (74519503240771546415415397440 : ℤ) := by decide +kernel
theorem trg16 : rows16.all targetCheck = true := by decide +kernel

def rows17 : List (List ℕ) := [[3,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,1,1,1,1]]
theorem src17 : rows17.all sourceCheck = true := by decide +kernel
theorem norm17 : (rows17.map (sourceTerm 23 X)).sum = (2215045612044064800 : ℤ) := by decide +kernel
theorem pos17 : (rows17.map (finiteEnergyTerm 23 X true)).sum = (6326943782686055291984239418400 : ℤ) := by decide +kernel
theorem neg17 : (rows17.map (finiteEnergyTerm 23 X false)).sum = (6329871066149484864692448967200 : ℤ) := by decide +kernel
theorem trg17 : rows17.all targetCheck = true := by decide +kernel

def rows18 : List (List ℕ) := [[3,2,2,2,2,2,2,2,2,2,1,1],[3,2,2,2,2,2,2,2,2,2,2]]
theorem src18 : rows18.all sourceCheck = true := by decide +kernel
theorem norm18 : (rows18.map (sourceTerm 23 X)).sum = (147268975563309600 : ℤ) := by decide +kernel
theorem pos18 : (rows18.map (finiteEnergyTerm 23 X true)).sum = (2784401903045511865248576444000 : ℤ) := by decide +kernel
theorem neg18 : (rows18.map (finiteEnergyTerm 23 X false)).sum = (2784596525690977332090777621600 : ℤ) := by decide +kernel
theorem trg18 : rows18.all targetCheck = true := by decide +kernel

def rows19 : List (List ℕ) := [[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src19 : rows19.all sourceCheck = true := by decide +kernel
theorem norm19 : (rows19.map (sourceTerm 23 X)).sum = (13638509698834500480 : ℤ) := by decide +kernel
theorem pos19 : (rows19.map (finiteEnergyTerm 23 X true)).sum = (46065941628665153712405256368000 : ℤ) := by decide +kernel
theorem neg19 : (rows19.map (finiteEnergyTerm 23 X false)).sum = (46066041890041597181217353013120 : ℤ) := by decide +kernel
theorem trg19 : rows19.all targetCheck = true := by decide +kernel


#print axioms trg19
end
end KiwiLean.S0047.FiniteAtlas23
